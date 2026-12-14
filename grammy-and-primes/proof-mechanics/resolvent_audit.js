"use strict";

function auditResolvent(){
  const check=(ok,msg)=>{if(!ok) throw Error(msg)};
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
  function Q(a,b=1n){a=BigInt(a);b=BigInt(b);check(b!==0n,"zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
  const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
  const neg=x=>[-x[0],x[1]], sub=(x,y)=>add(x,neg(y));
  const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]);
  const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],zero=Q(0),one=Q(1);
  const C=(a=0,b=0)=>[Array.isArray(a)?a:Q(a),Array.isArray(b)?b:Q(b)];
  const ca=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])],cn=x=>[neg(x[0]),neg(x[1])],cs=(x,y)=>ca(x,cn(y));
  const cm=(x,y)=>[sub(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0]))];
  const cd=(x,y)=>{let d=add(mul(y[0],y[0]),mul(y[1],y[1]));return cm(x,[div(y[0],d),div(neg(y[1]),d)])};
  const ce=(x,y)=>eq(x[0],y[0])&&eq(x[1],y[1]);
  function cp(x,k){let r=C(1);for(let j=0;j<k;j++)r=cm(r,x);return r}
  function qp(x,k){let r=one;for(let j=0;j<k;j++)r=mul(r,x);return r}
  function binom(n,k){let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n-j+1)/BigInt(j);return x}
  const fact=n=>{let f=1n;for(let k=2;k<=n;k++)f*=BigInt(k);return f};
  const points=[C(1),C(Q(1,2)),C(3),C(0,1),C(-2,3),C(Q(-1,1000),Q(1,1000)),C(Q(1,10000)),C(7,-9)];
  const nodes=Array.from({length:17},(_,i)=>Q(i,16));
  let slitChecks=0,inverseChecks=0,remainderChecks=0,momentEqualityChecks=0,momentSeparationChecks=0,resolventSeparationChecks=0,productIdentityChecks=0,boundaryControls=0;
  for(const v of points)for(const t of nodes){
    const w=cs(C(1),v),d=cs(C(1),cm(w,C(t)));
    check(!ce(d,C()),"slit denominator nonzero");slitChecks++;
    const inv=cd(C(1),d);check(ce(cm(d,inv),C(1)),"inverse identity");inverseChecks++;
    if(!ce(w,C())){check(!ce(cd(C(1),w),C(t)),"reciprocal outside interval");slitChecks++;}
    for(const n of [0,1,4,12]){
      const z=cm(w,C(t));
      let partial=C();for(let j=0;j<=n;j++)partial=ca(partial,cp(z,j));
      check(ce(inv,ca(partial,cm(cp(z,n+1),inv))),"exact geometric remainder");remainderChecks++;
    }
  }
  for(const t of nodes.slice(1)){
    const v=C(sub(one,div(one,t)));
    check(v[0][0]<=0n&&v[1][0]===0n,"pole on removed ray");
    check(ce(cs(C(1),cm(cs(C(1),v),C(t))),C()),"boundary pole");boundaryControls++;
  }
  function atomMoment(atoms,k){return atoms.reduce((s,a)=>add(s,mul(a.weight,qp(a.t,k))),zero)}
  function resolvent(atoms,w){return atoms.reduce((s,a)=>ca(s,cd(C(a.weight),cs(C(1),cm(w,C(a.t))))),C())}
  for(let m=2;m<=24;m++){
    const den=2n**BigInt(m-1);
    const pos=[],negAtoms=[];
    for(let j=0;j<=m;j++){
      const a={t:Q(j,m),weight:Q(binom(m,j),den)};
      (j%2===0?pos:negAtoms).push(a);
    }
    check(eq(atomMoment(pos,0),one)&&eq(atomMoment(negAtoms,0),one),"probability states");
    for(let k=0;k<m;k++){
      check(eq(atomMoment(pos,k),atomMoment(negAtoms,k)),"same first m moments");momentEqualityChecks++;
    }
    const exact=Q((m%2?-1n:1n)*fact(m),den*BigInt(m)**BigInt(m));
    check(eq(sub(atomMoment(pos,m),atomMoment(negAtoms,m)),exact)&&exact[0]!==0n,"first distinguishing moment");momentSeparationChecks++;
    for(const w of [C(Q(1,2)),C(-1),C(Q(1,3),Q(1,4)),C(Q(9,10)),C(0,Q(1,10))]){
      const a=cd(w,C(m));
      let prod=C(1);
      for(let j=0;j<=m;j++)prod=cm(prod,cs(C(1),cm(a,C(j))));
      const rhs=cd(cm(C(Q((m%2?-1n:1n)*fact(m),den)),cp(a,m)),prod);
      const diff=cs(resolvent(pos,w),resolvent(negAtoms,w));
      check(ce(diff,rhs),"finite difference resolvent formula");productIdentityChecks++;
      check(!ce(diff,C()),"different resolvents despite matching initial moments");resolventSeparationChecks++;
    }
  }
  return {scope:"exact rational complex finite-spectrum controls, not a test of RH",slitChecks,inverseChecks,remainderChecks,boundaryControls,momentEqualityChecks,momentSeparationChecks,resolventSeparationChecks,productIdentityChecks,maxMatchedOrder:23};
}
console.log(JSON.stringify(auditResolvent(), null, 2));
