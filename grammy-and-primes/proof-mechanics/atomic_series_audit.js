"use strict";

function auditAtomicSeries(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const abs=a=>a<0n?-a:a;
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);assert(b!==0n,"denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]}
 const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],le=(x,y)=>x[0]*y[1]<=y[0]*x[1],ab=x=>[abs(x[0]),x[1]];
 const zero=Q(0),one=Q(1);function pow(x,n){let p=one;for(let j=0;j<n;j++)p=mul(p,x);return p}
 const C=(a=0,b=0)=>[Array.isArray(a)?a:Q(a),Array.isArray(b)?b:Q(b)];
 const ca=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])],cn=x=>[neg(x[0]),neg(x[1])],cs=(x,y)=>ca(x,cn(y)),cm=(x,y)=>[sub(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0]))],ce=(x,y)=>eq(x[0],y[0])&&eq(x[1],y[1]),norm2=x=>add(pow(x[0],2),pow(x[1],2)),l1=x=>add(ab(x[0]),ab(x[1]));
 const cd=(x,y)=>cm(x,[div(y[0],norm2(y)),div(neg(y[1]),norm2(y))]);
 function cp(x,n){let p=C(1);for(let k=0;k<n;k++)p=cm(p,x);return p}
 const sum=xs=>xs.reduce(ca,C()),qs=xs=>xs.reduce(add,zero);
 const atom=(a,t)=>({a,t});
 const models=[
  [atom(C(1),C(0)),atom(C(Q(1,3)),C(1)),atom(C(Q(2,3)),C(Q(1,2)))],
  [atom(C(Q(1,3),Q(2,7)),C(Q(3,2),Q(1,2))),atom(C(Q(1,3),Q(-2,7)),C(Q(3,2),Q(-1,2)))],
  [atom(C(-1,2),C(2)),atom(C(2,-1),C(0,2)),atom(C(1),C(-2))],
  [atom(C(Q(1,7)),C(Q(-3,4),Q(1,3))),atom(C(Q(2,7),Q(1,2)),C(Q(1,2),Q(-1,4)))],
  [atom(C(Q(2,3)),C(Q(3,2),Q(1,2))),atom(C(Q(1,3)),C(-1,1))]
 ];
 const ws=[C(),C(Q(1,10)),C(Q(-1,4)),C(Q(1,5),Q(1,8)),C(Q(-1,7),Q(-1,5)),C(0,Q(9,20))];
 const coeff=(m,n)=>sum(m.map(x=>cm(x.a,cp(x.t,n))));
 const resolvent=(m,w)=>sum(m.map(x=>cd(x.a,cs(C(1),cm(w,x.t)))));
 let nodes=0,coeffBounds=0,gridFubini=0,exactRemainders=0,tailBounds=0,denominatorControls=0,infiniteWeightControls=0;
 for(const model of models){
  const M=qs(model.map(x=>l1(x.a)));
  for(const x of model){assert(le(norm2(x.t),Q(4)),"node norm bound");nodes++}
  for(let n=0;n<=20;n++){
   const c=coeff(model,n);
   assert(le(norm2(c),mul(pow(M,2),pow(Q(4),n))),"coefficient bound");coeffBounds++;
  }
  for(const w of ws){
   const q=mul(Q(2),l1(w));assert(!le(one,q),"majorant radius");
   for(const x of model){assert(!eq(norm2(cs(C(1),cm(w,x.t))),zero),"nonzero denominator");denominatorControls++}
   for(const N of [0,1,3,8,16,24]){
    const byOrder=sum(Array.from({length:N+1},(_,n)=>cm(coeff(model,n),cp(w,n))));
    const byAtom=sum(model.map(x=>sum(Array.from({length:N+1},(_,n)=>cm(x.a,cp(cm(w,x.t),n))))));
    assert(ce(byOrder,byAtom),"finite rectangular Fubini");gridFubini++;
    const rest=sum(model.map(x=>cm(cd(x.a,cs(C(1),cm(w,x.t))),cp(cm(w,x.t),N+1))));
    const err=cs(resolvent(model,w),byOrder);
    assert(ce(err,rest),"exact complex geometric remainder");exactRemainders++;
    const bound=div(mul(M,pow(q,N+1)),sub(one,q));
    assert(le(norm2(err),pow(bound,2)),"double series norm majorant");tailBounds++;
   }
  }
 }
 // A genuinely infinite geometric weight family with two alternating nodes.
 // The aggregate weights are exactly 2/3 and 1/3.
 const m=models.at(-1),t0=m[0].t,t1=m[1].t;
 for(const N of [1,2,3,4,8,16,24]){
  const trunc=Array.from({length:N},(_,i)=>atom(C(Q(1,2n**BigInt(i+1))),i%2?t1:t0));
  const missing=Q(1,2n**BigInt(N));
  for(let n=0;n<=12;n++){
   const err=cs(coeff(m,n),coeff(trunc,n));
   assert(le(norm2(err),pow(mul(missing,pow(Q(2),n)),2)),"infinite family coefficient truncation");infiniteWeightControls++;
  }
  for(const w of ws){
   const bound=div(missing,sub(one,mul(Q(2),l1(w))));
   assert(le(norm2(cs(resolvent(m,w),resolvent(trunc,w))),pow(bound,2)),"infinite family resolvent truncation");infiniteWeightControls++;
  }
 }
 return {scope:"exact synthetic complex atomic series, including a closed-form infinite geometric weight family; not an RH test",models:models.length,nodes,coeffBounds,gridFubini,exactRemainders,tailBounds,denominatorControls,infiniteWeightControls,total:nodes+coeffBounds+gridFubini+exactRemainders+tailBounds+denominatorControls+infiniteWeightControls};
}
console.log(JSON.stringify(auditAtomicSeries(), null, 2));
