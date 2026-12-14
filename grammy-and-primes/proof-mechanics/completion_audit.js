"use strict";

function replayCompletion(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const trim=a=>{a=a.slice();while(a.length&&a.at(-1)===0n)a.pop();return a};
  const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n)));
  const mul=(a,b)=>{if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)};
  const scale=(a,c)=>trim(a.map(x=>x*c));
  const pow=(a,n)=>{let p=[1n];for(let i=0;i<n;i++)p=mul(p,a);return p};
  const diff=a=>trim(a.slice(1).map((c,i)=>c*BigInt(i+1)));
  function shift(a,z){let r=[];for(let i=a.length-1;i>=0;i--)r=add(mul(r,[z,1n]),[a[i]]);return r}
  function order(a,z){const v=shift(a,z);return v.length?v.findIndex(x=>x!==0n):Infinity}
  let orderChecks=0,productChecks=0,obstructionChecks=0;
  for(const z of [-3n,-1n,0n,2n,5n])for(let m=1;m<=12;m++)for(const c of [-2n,1n,3n]){
    const h=mul(pow([-z,1n],m),[c-z,1n,2n*0n]); // h_other(z)=c != 0
    assert(order(h,z)===m,"zero multiplicity");orderChecks++;
    assert(order(diff(h),z)===m-1,"derivative order drop");orderChecks++;
    for(let k=0;k<=8;k++){
      const g=mul(pow([-z,1n],k),[1n-z,1n]);
      const prod=mul(h,g);
      assert(order(prod,z)===m+k,"product order");productChecks++;
      assert(order(add(diff(h),scale(prod,-1n)),z)===m-1,"log derivative identity impossible");obstructionChecks++;
    }
    assert(order(add(diff(h),mul(h,[])),z)===m-1,"zero multiplier control");obstructionChecks++;
  }
  // Common denominator D for support coordinates and integral weight.
  // For polynomial p of degree d, evalN = D^d p(x/D).
  function evalN(p,x,D,d){return p.reduce((s,c,i)=>s+c*x**BigInt(i)*D**BigInt(d-i),0n)}
  const D=16n, x=[0n,1n,3n,8n,13n,16n],w=[2n,3n,5n,7n,11n,13n];
  let gramChecks=0,csChecks=0,contractChecks=0,nullChecks=0;
  for(let d=0;d<=9;d++)for(let seed=0;seed<40;seed++){
    const p=Array.from({length:d+1},(_,i)=>BigInt(((seed+5)*(i+2)%19)-9));
    const y=Array.from({length:d+1},(_,i)=>BigInt(((seed+11)*(i+7)%23)-11));
    const pv=x.map(t=>evalN(p,t,D,d)),yv=x.map(t=>evalN(y,t,D,d));
    const q0=pv.reduce((s,v,i)=>s+w[i]*v*v,0n);
    const lower=pv.reduce((s,v,i)=>s+w[i]*x[i]*v*v,0n);
    const upper=pv.reduce((s,v,i)=>s+w[i]*(D-x[i])*v*v,0n);
    const q2=pv.reduce((s,v,i)=>s+w[i]*x[i]*x[i]*v*v,0n);
    assert(lower>=0n&&upper>=0n&&lower+upper===D*q0,"localizer splitting");gramChecks++;
    assert(q2<=D*D*q0,"shift contraction");contractChecks++;
    const yy=yv.reduce((s,v,i)=>s+w[i]*x[i]*v*v,0n);
    const cross=pv.reduce((s,v,i)=>s+w[i]*x[i]*v*yv[i],0n);
    assert(cross*cross<=lower*yy,"localizer Cauchy Schwarz");csChecks++;
  }
  const annihilator=x.reduce((p,t)=>mul(p,[-t,D]),[1n]);
  for(let n=0;n<16;n++){
    const p=mul(annihilator,pow([1n,1n],n));
    for(const t of x){assert(evalN(p,t,D,p.length-1)===0n,"nonzero null polynomial");nullChecks++;}
    const xp=mul([0n,1n],p);
    for(const t of x){assert(evalN(xp,t,D,xp.length-1)===0n,"shift preserves nullspace");nullChecks++;}
  }
  return {scope:"exact synthetic regression for completion and arbitrary-multiplicity analytic order; not an RH test",orderChecks,productChecks,obstructionChecks,gramChecks,csChecks,contractChecks,nullChecks}
}
console.log(JSON.stringify(replayCompletion(), null, 2));
