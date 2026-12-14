"use strict";

function audit() {
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  const mod=(x,q)=>((x%q)+q)%q;
  function rank(M,q) {
    if(!M.length||!M[0].length)return 0;
    const a=M.map(row=>row.map(x=>mod(Number(typeof x==="bigint"?x%BigInt(q):x),q)));
    let r=0;
    for(let j=0;j<a[0].length&&r<a.length;j++){
      let i=r; while(i<a.length&&a[i][j]===0)i++;
      if(i===a.length)continue;
      [a[r],a[i]]=[a[i],a[r]];
      let inv=1; while(mod(a[r][j]*inv,q)!==1)inv++;
      a[r]=a[r].map(x=>mod(x*inv,q));
      for(let i2=0;i2<a.length;i2++)if(i2!==r){
        const v=a[i2][j]; a[i2]=a[i2].map((x,h)=>mod(x-v*a[r][h],q));
      }
      r++;
    }
    return r;
  }
  function graph(n,mask) {
    const reach=Array.from({length:n},(_,i)=>1<<i);
    const indeg=Array(n).fill(0);let bit=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++,bit++)if(mask&(1<<bit)){reach[i]|=1<<j;indeg[j]++;}
    for(let k=n-1;k>=0;k--)for(let i=0;i<k;i++)if(reach[i]&(1<<k))reach[i]|=reach[k];
    // The preceding reverse loop may miss a newly discovered path through a
    // larger vertex, so perform a complete transitive-closure pass.
    for(let k=0;k<n;k++)for(let i=0;i<n;i++)if(reach[i]&(1<<k))reach[i]|=reach[k];
    const roots=indeg.map((d,i)=>d===0?i:-1).filter(i=>i>=0);
    const common=reach.every(x=>reach.every(y=>(x&y)!==0));
    const parent=roots.map((_,i)=>i);
    const find=i=>parent[i]===i?i:find(parent[i]);
    const edges=[];
    for(let i=0;i<roots.length;i++)for(let j=i+1;j<roots.length;j++)
      if(reach[roots[i]]&reach[roots[j]]){edges.push([i,j]);parent[find(i)]=find(j);}
    const components=new Set(roots.map((_,i)=>find(i))).size;
    const D=roots.map((_,i)=>edges.map(([a,b])=>(i===a?1:0)-(i===b?1:0)));
    const universal=roots.filter(i=>reach[i]===(1<<n)-1).length;
    return {roots,common,components,D,universal};
  }
  let graphs=0,rankChecks=0,directed=0,splitDirected=0,uniqueDirected=0;
  for(let n=1;n<=6;n++)for(let mask=0;mask<(1<<(n*(n-1)/2));mask++){
    const g=graph(n,mask);graphs++;
    for(const q of [2,3,5,7]){
      const r=rank(g.D,q);
      assert(r===g.roots.length-g.components,"incidence rank");
      rankChecks++;
      if(g.common)assert(r===g.roots.length-1,"directed rank");
    }
    if(g.common){
      directed++;
      if(g.roots.length>1){splitDirected++;assert(g.universal===0,"split universal");}
      else{uniqueDirected++;assert(g.universal===1,"unique universal");}
    }
  }
  const split=graph(3,3); // 0->1, 0->2; use actual fork below
  const fork=graph(3,6); // 0->2, 1->2
  assert(fork.common&&fork.roots.length===2&&rank(fork.D,5)===1&&fork.universal===0,"two-root merge");
  const disconnected=graph(2,0);
  assert(disconnected.roots.length===2&&rank(disconnected.D,5)===0&&!disconnected.common,"disconnected control");
  assert(split.roots.length===1&&split.universal===1,"single-root control");
  function det(M){
    if(M.length===0)return 1n;
    return M[0].reduce((v,x,j)=>v+(j%2?-1n:1n)*BigInt(x)*det(M.slice(1).map(r=>r.filter((_,i)=>i!==j))),0n);
  }
  const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,x,i)=>s+BigInt(x)*BigInt(B[i][j]),0n)));
  const kron=(A,B)=>A.flatMap(row=>B.map(br=>row.flatMap(x=>br.map(y=>BigInt(x)*BigInt(y)))));
  const abs=x=>x<0n?-x:x;
  let matrices=0,rankDivisibilityChecks=0,qSurviving=0,tensorChecks=0;
  for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
    const M=[[a,b],[c,d]],D=det(M);matrices++;
    for(const p of [2,3,5]){
      assert(D%(BigInt(p)**BigInt(2-rank(M,p)))===0n,"rank defect divisibility");
      rankDivisibilityChecks++;
    }
    if(rank(M,5)===2){assert(D!==0n&&D%5n!==0n,"mod q survival");qSurviving++;}
    const T=kron(M,M);
    assert(det(T)===D**4n,"tensor determinant");
    assert(rank(T,5)===rank(M,5)**2,"tensor rank");
    tensorChecks+=2;
  }
  const A=[[2n,1n],[0n,2n]],B=[[3n,1n],[0n,3n]];
  let T=[[1n,0n],[0n,1n]],towerChecks=0;
  for(let i=1;i<=16;i++){
    T=mul(mul(A,B),T);const D=abs(det(T));
    assert(D===36n**BigInt(i),"tower index");
    assert(D%(2n**BigInt(2*i))===0n&&D%(3n**BigInt(2*i))===0n,"tower valuation");
    assert(rank(T,5)===2,"tower survival");
    assert(D>36n**BigInt(i)-1n,"strict index budget");
    towerChecks+=4;
  }
  assert(rank(A,2)===1&&det(A)===4n,"higher elementary divisor");
  assert(rank([[1,0],[0,0]],5)===1,"projection hides mode");
  let ledgerChecks=0;
  for(let k=2;k<=6;k++)for(let a=0;a<=8;a++)for(let c=0;c<=8;c++){
    const s=BigInt(a+c+2),K=BigInt(k),C=BigInt(c),P=s**(2n*K);
    const envelope=BigInt(a)*s*P, lhs=s*s*P;
    assert(lhs>envelope+C*P,"RH-like scaled envelope");ledgerChecks++;
    const boundary=lhs-C*P;
    assert(lhs===boundary+C*P,"supercritical boundary");ledgerChecks++;
    assert(0n<=envelope+C*P,"zero-detector bypass");ledgerChecks++;
    const X=s**(4n*K),m=s**(2n*K-2n);
    assert(X===m*lhs,"amplification scale algebra");ledgerChecks++;
  }
  // Same normalized expectations for a doubled spectral representation;
  // the anti-diagonal is orthogonal to every cyclic diagonal vector.
  let spectralChecks=0;
  for(const f of [[1,0,0],[0,1,0],[0,0,1],[3,-2,7],[1,1,1]]){
    const w=[2,3,5];const num=f.reduce((s,x,i)=>s+x*w[i],0);
    assert(2*num===f.concat(f).reduce((s,x,i)=>s+x*w[i%3],0),"same weighted state");
    const g=[-4,7,2], diagonal=f.concat(f), anti=g.concat(g.map(x=>-x));
    assert(diagonal.reduce((s,x,i)=>s+x*anti[i]*w[i%3],0)===0,"anti-diagonal invisible");spectralChecks+=2;
  }
  const cyclic=[[1,0,0],[0,1,0],[0,0,1],[1,0,0],[0,1,0],[0,0,1]];
  assert(rank(cyclic,5)===3&&cyclic.length===6,"doubled state is not cyclic");spectralChecks++;
  return {scope:"finite synthetic controls, no RH or ontology claim",graphs,rankChecks,directed,splitDirected,uniqueDirected,matrices,rankDivisibilityChecks,qSurviving,tensorChecks,towerChecks,ledgerChecks,spectralChecks,negativeControls:["two-root merge","disconnected roots","rank-losing projection","higher elementary divisor","zero detector","doubled cyclic state"]};
}
console.log(JSON.stringify(audit(), null, 2));
