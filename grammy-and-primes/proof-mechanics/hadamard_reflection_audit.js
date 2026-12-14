"use strict";

function auditReflection(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
  function Q(a,b=1n){a=BigInt(a);b=BigInt(b);assert(b!==0n,"zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
  const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]), neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],le=(x,y)=>x[0]*y[1]<=y[0]*x[1],lt=(x,y)=>!le(y,x);
  const q0=Q(0),q1=Q(1);
  const C=(a=0,b=0)=>[Array.isArray(a)?a:Q(a),Array.isArray(b)?b:Q(b)];
  const zero=C(),one=C(1);
  const ca=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])],cn=x=>[neg(x[0]),neg(x[1])],cs=(x,y)=>ca(x,cn(y)),cm=(x,y)=>[sub(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0]))],ce=(x,y)=>eq(x[0],y[0])&&eq(x[1],y[1]),abs2=x=>add(mul(x[0],x[0]),mul(x[1],x[1]));
  function ci(x){let d=abs2(x);return [div(x[0],d),div(neg(x[1]),d)]}
  const cd=(x,y)=>cm(x,ci(y));
  function cp(x,n){let p=one;for(let i=0;i<n;i++)p=cm(p,x);return p}
  function qp(x,n){let p=q1;for(let i=0;i<n;i++)p=mul(p,x);return p}
  const csum=a=>a.reduce(ca,zero),qsum=a=>a.reduce(add,q0);
  const on=(y,m=1)=>[{z:C(0,y),m},{z:C(0,neg(Array.isArray(y)?y:Q(y))),m}];
  const quartet=(x,y,m=1)=>[1,-1].flatMap(a=>[1,-1].map(b=>({z:C(mul(Q(a),x),mul(Q(b),y)),m})));
  // z = rho - 1/2. All lists are complete synthetic centered zero sets.
  const spectra=[
    on(Q(2)),
    [...on(Q(2),2),...on(Q(3)),...on(Q(5),3)],
    [...quartet(Q(1,3),Q(2)),...on(Q(3),2)],
    [...quartet(Q(2,5),Q(1,2),2),...quartet(Q(1,7),Q(5,2))],
    [{z:zero,m:2},...on(Q(2)),...on(Q(4),2)],
    [...quartet(Q(49,100),Q(1,100),1),...on(Q(1),1)]
  ];
  const us=[C(1),C(Q(3,2)),C(Q(3,4),Q(1,5)),C(Q(2),Q(3)),C(Q(1,2),Q(1,20))];
  let reflectedTerms=0, reflectedSums=0, massTerms=0, reality=0, majorants=0, seriesChecks=0, positivityChecks=0, tailChecks=0, centralChecks=0;
  const d=z=>cs(one,cp(z,2)),weight=a=>cd(C(a.m),cm(C(2),d(a.z)));
  function coeff(sp,n){return csum(sp.map(a=>cd(C(a.m),cm(C(2),cp(d(a.z),n+1)))))}
  // Exact independent polynomial derivative: centered factor P(u), log derivative
  // evaluated by formal polynomial multiplication, not inverse-root summation.
  function pmul(a,b){let c=Array(a.length+b.length-1).fill(zero);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=ca(c[i+j],cm(a[i],b[j]));return c}
  function peval(p,u){return p.reduceRight((a,v)=>ca(cm(a,u),v),zero)}
  function pder(p){return p.slice(1).map((a,i)=>cm(C(i+1),a))}
  for(const sp of spectra){
    let P=[one];
    for(const a of sp)for(let i=0;i<a.m;i++)P=pmul(P,[cn(a.z),one]);
    const A=coeff(sp,0);
    assert(eq(A[1],q0)&&lt(q0,A[0]),"positive real normalization");reality++;
    for(const a of sp){
      assert(lt(q0,weight(a)[0]),"each real normalization contribution positive");massTerms++;
      const gamma2=mul(a.z[1],a.z[1]),lower=add(Q(3,4),gamma2);
      assert(lt(lower,d(a.z)[0]),"strip denominator real part bound");majorants++;
      assert(le(mul(lower,lower),abs2(d(a.z))),"strip denominator modulus bound");majorants++;
    }
    for(const u of us){
      const w=cs(one,cp(u,2)),hu=cp(u,2);
      let left=zero,right=zero;
      for(const a of sp){
        const r=cd(cs(ci(cs(u,a.z)),ci(cs(cn(u),a.z))),cm(C(4),u));
        const s=ci(cm(C(2),cs(hu,cp(a.z,2))));
        assert(ce(r,s),"reflected kernel");reflectedTerms++;
        left=ca(left,cm(C(a.m),r));right=ca(right,cm(C(a.m),s));
      }
      assert(ce(left,right),"reflected sum");reflectedSums++;
      const independent=cd(peval(pder(P),u),cm(cm(C(2),u),peval(P,u)));
      assert(ce(independent,right),"independent polynomial log derivative");reflectedSums++;
    }
    for(let n=0;n<=16;n++){assert(eq(coeff(sp,n)[1],q0),"all-order coefficient reality on synthetic list");reality++}
    // Coefficient series with an exact finite geometric remainder at complex w.
    for(const w of [C(Q(1,4)),C(Q(-1,5),Q(1,7)),C(0,Q(1,3))]){
      const rhs=csum(sp.map(a=>cd(C(a.m),cm(C(2),cs(d(a.z),w)))));
      for(const N of [0,1,4,8,16]){
        const partial=csum(Array.from({length:N+1},(_,n)=>cm(coeff(sp,n),cp(w,n))));
        const rest=csum(sp.map(a=>{
          const q=cd(w,d(a.z));
          return cm(cd(C(a.m),cm(C(2),cs(d(a.z),w))),cp(q,N+1));
        }));
        assert(ce(rhs,ca(partial,rest)),"exact coefficient remainder");seriesChecks++;
      }
    }
    const isLine=sp.every(a=>eq(a.z[0],q0));
    if(isLine){
      const atoms=sp.map(a=>({t:div(q1,add(q1,qp(a.z[1],2))),mass:div(weight(a)[0],A[0]),gamma2:qp(a.z[1],2)}));
      assert(eq(qsum(atoms.map(a=>a.mass)),q1),"normalized mass");positivityChecks++;
      for(let n=0;n<=16;n++){
        const normalized=div(coeff(sp,n)[0],A[0]);
        assert(eq(normalized,qsum(atoms.map(a=>mul(a.mass,qp(a.t,n))))),"positive moment representation");positivityChecks++;
        for(const H of [0,1,2,3,4,6]){
          const tail=qsum(atoms.filter(a=>le(Q(H*H),a.gamma2)).map(a=>mul(a.mass,qp(a.t,n))));
          const bound=qp(div(q1,Q(1+H*H)),n);
          assert(le(q0,tail)&&le(tail,bound),"normalized high ordinate tail");tailChecks++;
        }
      }
      for(let k=0;k<12;k++){
        const p=t=>add(sub(qp(t,3),mul(Q(k-4),t)),Q(k-6));
        for(const kind of [0,1]){
          const val=qsum(atoms.map(a=>mul(mul(a.mass,kind?sub(q1,a.t):a.t),qp(p(a.t),2))));
          assert(le(q0,val),"Hausdorff localizer");positivityChecks++;
        }
      }
      for(const a of sp.filter(a=>ce(a.z,zero))){assert(eq(weight(a)[0],Q(a.m,2)),"central even multiplicity factor");centralChecks++;}
    }
  }
  return {scope:"exact synthetic centered spectra; not zeta zero data or a test of RH",spectra:spectra.length,reflectedTerms,reflectedSums,massTerms,reality,majorants,seriesChecks,positivityChecks,tailChecks,centralChecks,total:reflectedTerms+reflectedSums+massTerms+reality+majorants+seriesChecks+positivityChecks+tailChecks+centralChecks};
}
console.log(JSON.stringify(auditReflection(), null, 2));
