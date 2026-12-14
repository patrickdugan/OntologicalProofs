"use strict";

function auditChebyshev(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const abs=a=>a<0n?-a:a;
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);assert(b!==0n,"denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
 const q0=Q(0),q1=Q(1),add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
 const C=(a=0,b=0)=>[Array.isArray(a)?a:Q(a),Array.isArray(b)?b:Q(b)];
 const zero=C(),one=C(1),ca=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])],cn=x=>[neg(x[0]),neg(x[1])],cs=(x,y)=>ca(x,cn(y)),cm=(x,y)=>[sub(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0]))],ce=(x,y)=>eq(x[0],y[0])&&eq(x[1],y[1]),n2=x=>add(mul(x[0],x[0]),mul(x[1],x[1]));
 const ci=x=>[div(x[0],n2(x)),div(neg(x[1]),n2(x))],cd=(x,y)=>cm(x,ci(y));
 function cp(x,n){let a=one;for(let j=0;j<n;j++)a=cm(a,x);return a}
 const sum=xs=>xs.reduce(ca,zero);
 // Each input represents a reflected pair of synthetic centered zeros.
 // Their combined weight is multiplicity times the reciprocal squared node.
 const line=(g,m=1)=>[{u:C(0,g),m}];
 const off=(d,g,m=1)=>[{u:C(d,g),m},{u:C(d,neg(Array.isArray(g)?g:Q(g))),m}];
 const models=[
  {name:"positive-line",atoms:[...line(2),...line(3,2),...line(5)]},
  {name:"central-even-multiplicity",atoms:[...line(0),...line(2,3)]},
  {name:"off-axis-low",atoms:[...off(Q(1,3),1),...line(3)]},
  {name:"off-axis-conjugate",atoms:[...off(Q(2,5),Q(1,2),2),...line(1,5)]},
  {name:"off-axis-high",atoms:[...off(Q(1,4),8),...line(2,2)]}
 ];
 let nodes=0,rootIdentities=0,transforms=0,reality=0,positiveBounds=0,generatingIdentities=0,finiteRemainders=0,offAxisMargins=0;
 const results=[];
 const N=32, horizon=256;
 let P=[[1n],[-1n,2n]];
 for(let n=1;n<N;n++){
  const c=Array(P[n].length+1).fill(0n);
  P[n].forEach((v,k)=>{c[k]-=2n*v;c[k+1]+=4n*v});
  P[n-1].forEach((v,k)=>c[k]-=v);
  P.push(c);
 }
 for(const model of models){
  const atoms=model.atoms.map(a=>{
   const t=ci(cs(one,cp(a.u,2))), x=cs(cm(C(2),t),one), b=cm(C(a.m),t), r=cd(cs(one,a.u),ca(one,a.u));
   assert(ce(ca(r,ci(r)),cm(C(2),x)),"Joukowski root");rootIdentities++;
   const rp=n2(r),delta=a.u[0],g=a.u[1];
   const expected=div(add(mul(sub(q1,delta),sub(q1,delta)),mul(g,g)),add(mul(add(q1,delta),add(q1,delta)),mul(g,g)));
   assert(eq(rp,expected),"exact conformal pole radius");nodes++;
   if(delta[0]===0n)assert(eq(rp,q1),"line maps to circle");
   else{assert(le(q0,rp)&&!le(q1,rp),"off-axis maps into disk");offAxisMargins++}
   return {t,x,b,r};
  });
  const A=sum(atoms.map(a=>a.b)), isLine=model.atoms.every(a=>a.u[0][0]===0n);
  assert(eq(A[1],q0)&&A[0][0]>0n,"real positive mass");reality++;
  const raw=Array.from({length:N+1},(_,n)=>sum(atoms.map(a=>cm(a.b,cp(a.t,n)))));
  const T=atoms.map(a=>[one,a.x]);
  let firstViolation=null;
  for(let n=0;n<=horizon;n++){
   if(n>=2)for(let i=0;i<atoms.length;i++)T[i].push(cs(cm(cm(C(2),atoms[i].x),T[i][n-1]),T[i][n-2]));
   const v=sum(atoms.map((a,i)=>cm(a.b,T[i][n])));
   assert(eq(v[1],q0),"real Chebyshev trace");reality++;
   if(n<=N){
    const fromRaw=sum(P[n].map((c,k)=>cm(C(c),raw[k])));
    assert(ce(v,fromRaw),"triangular polynomial transform");transforms++;
    for(let i=0;i<atoms.length;i++){
      const z=atoms[i].r;
      assert(ce(T[i][n],cm(C(Q(1,2)),ca(cp(z,n),cp(ci(z),n)))),"two-root trace");rootIdentities++;
    }
   }
   const exceeds=!le(n2(v),n2(A));
   if(isLine){assert(!exceeds,"sharp mass bound");positiveBounds++}
   else if(exceeds&&firstViolation===null)firstViolation=n;
  }
  if(!isLine)assert(firstViolation!==null,"synthetic off-axis model must violate within registered horizon");
  for(const z of [C(Q(1,10)),C(Q(-1,4)),C(Q(1,5),Q(1,7)),C(0,Q(1,3))]){
   const w=cd(cm(C(4),z),cp(ca(one,z),2));
   const u=cd(cs(one,z),ca(one,z));
   assert(ce(cs(one,w),cp(u,2)),"Cayley change");generatingIdentities++;
   const U=sum(atoms.map(a=>cd(cm(a.b,cs(one,cm(a.x,z))),ca(cs(one,cm(cm(C(2),a.x),z)),cp(z,2)))));
   const F=sum(atoms.map(a=>cd(a.b,cs(one,cm(w,a.t)))));
   assert(ce(cs(cm(C(2),U),A),cm(u,F)),"Chebyshev resolvent transform");generatingIdentities++;
   for(let i=0;i<atoms.length;i++){
    const a=atoms[i],den=ca(cs(one,cm(cm(C(2),a.x),z)),cp(z,2));
    for(const k of [0,1,4,8,16,32]){
     const partial=sum(T[i].slice(0,k+1).map((v,n)=>cm(v,cp(z,n))));
     const rhs=ca(cs(cs(one,cm(a.x,z)),cm(T[i][k+1],cp(z,k+1))),cm(T[i][k],cp(z,k+2)));
     assert(ce(cm(den,partial),rhs),"finite generating remainder");finiteRemainders++;
    }
   }
  }
  results.push({model:model.name,pairedAtoms:atoms.length,firstSharpBoundViolation:firstViolation,minPoleRadiusSquared:atoms.map(a=>n2(a.r)).reduce((a,b)=>le(a,b)?a:b).map(String).join("/")});
 }
 return {scope:"exact rational complex synthetic paired zeros; not zeta zero data or a test of actual RH",horizon,transformDegree:N,models:results,checks:{nodes,rootIdentities,transforms,reality,positiveBounds,generatingIdentities,finiteRemainders,offAxisMargins},total:nodes+rootIdentities+transforms+reality+positiveBounds+generatingIdentities+finiteRemainders+offAxisMargins};
}
console.log(JSON.stringify(auditChebyshev(), null, 2));
