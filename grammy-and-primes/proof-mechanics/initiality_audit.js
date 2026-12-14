"use strict";

function auditInitiality(){
  const check=(b,m)=>{if(!b)throw Error(m)};
  const abs=a=>a<0n?-a:a;
  function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
  function Q(a,b=1n){a=BigInt(a);b=BigInt(b);check(b!==0n,"denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
  const zero=Q(0),one=Q(1);
  const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
  const mat=(m,n,f)=>Array.from({length:m},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
  const id=n=>mat(n,n,(i,j)=>i===j?one:zero), tr=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]);
  const mm=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((s,x,k)=>add(s,mul(x,B[k][j])),zero));
  const me=(A,B)=>A.length===B.length&&A[0].length===B[0].length&&A.every((r,i)=>r.every((x,j)=>eq(x,B[i][j])));
  const diag=xs=>mat(xs.length,xs.length,(i,j)=>i===j?xs[i]:zero);
  const col=xs=>xs.map(x=>[x]);
  function inv(A){
    let n=A.length,a=A.map((r,i)=>r.concat(id(n)[i]));
    for(let j=0;j<n;j++){
      let i=j;while(i<n&&eq(a[i][j],zero))i++;
      check(i<n,"singular basis");[a[j],a[i]]=[a[i],a[j]];
      const d=a[j][j];a[j]=a[j].map(x=>div(x,d));
      for(let i=0;i<n;i++)if(i!==j){const c=a[i][j];a[i]=a[i].map((x,k)=>sub(x,mul(c,a[j][k])))}
    }
    return a.map(r=>r.slice(n));
  }
  function house(v){
    let den=v.reduce((s,x)=>add(s,mul(x,x)),zero);
    return mat(v.length,v.length,(i,j)=>sub(i===j?one:zero,div(mul(Q(2),mul(v[i],v[j])),den)));
  }
  function orbit(T,o,n){let a=[],p=o;for(let j=0;j<n;j++){a.push(p.map(r=>r[0]));p=mm(T,p)}return tr(a)}
  let cases=0,orthogonality=0,uniqueRecovery=0,intertwining=0,observations=0,gram=0,hidden=0,finitePrefix=0,rejected=0;
  for(let k=2;k<=6;k++)for(const h of [0,1,3])for(const seed of [1,2]){
    cases++;
    const n=k+h;
    const nodes=Array.from({length:k},(_,i)=>Q(i+1,k+1));
    const T=diag(nodes),o=col(Array.from({length:k},(_,i)=>Q(i+seed+1)));
    const V=orbit(T,o,k),Vi=inv(V);
    check(me(mm(V,Vi),id(k)),"invertible cyclic Vandermonde");uniqueRecovery++;
    const R=mm(house(Array.from({length:n},(_,i)=>Q(i+1+seed))),house(Array.from({length:n},(_,i)=>Q((i%2?-1:1)*(n-i+seed)))));
    check(me(mm(tr(R),R),id(n)),"rational orthogonal change of basis");orthogonality++;
    const U=mat(n,k,(i,j)=>R[i][j]);
    const D=diag(nodes.concat(Array.from({length:h},(_,i)=>Q(i+1,h+2))));
    const S=mm(mm(R,D),tr(R)),v=mm(U,o),W=orbit(S,v,k);
    const recovered=mm(W,Vi);
    check(me(recovered,U),"unique isometry recovered from full basis");uniqueRecovery++;
    check(me(mm(tr(U),U),id(k)),"isometry");orthogonality++;
    check(me(mm(U,o),v),"pointed");intertwining++;
    check(me(mm(U,T),mm(S,U)),"operator intertwiner");intertwining++;
    const A=orbit(T,o,2*k+4),B=orbit(S,v,2*k+4);
    for(let j=0;j<2*k+4;j++){
      check(me(mm(U,col(A.map(r=>r[j]))),col(B.map(r=>r[j]))),"all tested observations");observations++;
    }
    check(me(mm(tr(A),A),mm(tr(B),B)),"Gram equality");gram++;
    if(h){
      const Z=mat(n,h,(i,j)=>R[i][k+j]);
      check(me(mm(tr(U),Z),mat(k,h,()=>zero)),"hidden sector orthogonal");hidden++;
      check(me(mm(tr(Z),Z),id(h)),"hidden sector nonzero orthonormal");hidden++;
      check(me(mm(S,Z),mm(Z,diag(Array.from({length:h},(_,i)=>Q(i+1,h+2))))),"hidden generator invariant");hidden++;
      check(me(mm(tr(Z),B),mat(h,2*k+4,()=>zero)),"hidden sector invisible");hidden++;
    }
    // Householder reflection across the span of the first k-1 observations.
    // The last row of V^-1 annihilates that span.
    const J=house(Vi[k-1]),bad=mm(U,J);
    check(me(mm(tr(bad),bad),id(k)),"alternate isometry");finitePrefix++;
    for(let j=0;j<k-1;j++){
      const x=col(V.map(r=>r[j]));
      check(me(mm(bad,x),mm(U,x)),"prefix equality");finitePrefix++;
    }
    check(!me(mm(bad,col(V.map(r=>r[k-1]))),col(W.map(r=>r[k-1]))),"last observation separates");rejected++;
    check(!me(mm(bad,T),mm(S,bad)),"intertwiner rejection");rejected++;
  }
  return {scope:"exact rational finite positive cyclic models and larger ambient Hilbert representations; no xi computation",cases,orthogonality,uniqueRecovery,intertwining,observations,gram,hidden,finitePrefix,rejected,total:orthogonality+uniqueRecovery+intertwining+observations+gram+hidden+finitePrefix+rejected};
}
console.log(JSON.stringify(auditInitiality(), null, 2));
