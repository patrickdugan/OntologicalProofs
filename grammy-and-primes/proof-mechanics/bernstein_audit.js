"use strict";

function auditBernstein(){
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
  function Q(a,b=1n){a=BigInt(a);b=BigInt(b);check(b!==0n,"zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
  const add=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]), neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],le=(x,y)=>x[0]*y[1]<=y[0]*x[1];
  const zero=Q(0),one=Q(1),sum=xs=>xs.reduce(add,zero);
  function pow(x,k){let a=one;for(let i=0;i<k;i++)a=mul(a,x);return a}
  function choose(n,k){if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}
  function falling(n,k){let p=1n;for(let i=0;i<k;i++)p*=BigInt(n-i);return p}
  const C=(a=0,b=0)=>[Array.isArray(a)?a:Q(a),Array.isArray(b)?b:Q(b)];
  const ca=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])],cn=x=>[neg(x[0]),neg(x[1])],cs=(x,y)=>ca(x,cn(y)),cm=(x,y)=>[sub(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[0],y[1]),mul(x[1],y[0]))],abs2=x=>add(pow(x[0],2),pow(x[1],2));
  const cd=(x,y)=>cm(x,[div(y[0],abs2(y)),div(neg(y[1]),abs2(y))]);
  const models=[
    [{t:Q(0),w:Q(1,3)},{t:Q(1),w:Q(2,3)}],
    [{t:Q(1,2),w:one}],
    [{t:Q(1,7),w:Q(2,11)},{t:Q(4,7),w:Q(3,11)},{t:Q(6,7),w:Q(6,11)}],
    [{t:Q(0),w:Q(1,8)},{t:Q(1,9),w:Q(2,8)},{t:Q(4,9),w:Q(1,8)},{t:Q(8,9),w:Q(3,8)},{t:one,w:Q(1,8)}]
  ];
  const vs=[C(1),C(Q(1,2)),C(4),C(0,1),C(-1,2),C(Q(-1,100),Q(1,100)),C(Q(1,1000)),C(3,-5)];
  const res=(model,v)=>model.reduce((s,a)=>ca(s,cd(C(a.w),ca(C(1),cm(cs(v,C(1)),C(a.t))))),C());
  let mass=0,nonneg=0,difference=0,factorial=0,resolventBounds=0,secondMoment=0;
  for(const model of models){
    check(eq(sum(model.map(a=>a.w)),one),"model mass");
    for(const n of [1,2,3,4,5,8,12,16,24,32]){
      const moments=Array.from({length:n+1},(_,k)=>sum(model.map(a=>mul(a.w,pow(a.t,k)))));
      const grid=Array.from({length:n+1},(_,k)=>{
        const direct=mul(Q(choose(n,k)),sum(model.map(a=>mul(a.w,mul(pow(a.t,k),pow(sub(one,a.t),n-k))))));
        let delta=zero;for(let j=0;j<=n-k;j++)delta=add(delta,mul(Q((j%2?-1n:1n)*choose(n-k,j)),moments[k+j]));
        check(eq(direct,mul(Q(choose(n,k)),delta)),"Bernstein weight from moments");difference++;
        check(le(zero,direct),"positive grid weight");nonneg++;
        return {t:Q(k,n),w:direct};
      });
      check(eq(sum(grid.map(a=>a.w)),one),"Bernstein partition mass");mass++;
      for(let k=0;k<=Math.min(n,8);k++){
        const a=sum(grid.map((v,j)=>mul(v.w,Q(falling(j,k),falling(n,k)))));
        check(eq(a,moments[k]),"factorial moments exact");factorial++;
      }
      if(n>=2){
        const q=sum(grid.map(a=>mul(a.w,pow(a.t,2))));
        const target=add(moments[2],div(sub(moments[1],moments[2]),Q(n)));
        check(eq(q,target),"second moment bias exact");secondMoment++;
      }
      for(const v of vs){
        const d=cs(v,C(1)),d2=abs2(d);
        let m2=one;
        if(d2[0]!==0n){
          let t=div(neg(d[0]),d2);if(!le(zero,t))t=zero;if(!le(t,one))t=one;
          m2=abs2(ca(C(1),cm(d,C(t))));
        }
        check(m2[0]>0n,"slit denominator margin");
        const err2=abs2(cs(res(grid,v),res(model,v)));
        const rhs=div(pow(d2,2),mul(Q(16n*BigInt(n)**2n),pow(m2,3)));
        check(le(err2,rhs),"O(1/N) uniform resolvent error");resolventBounds++;
      }
    }
  }
  // A real, signed atomic functional with total mass 1 violates a
  // Bernstein weight. This is a negative control, not a zeta spectrum.
  const signed=[{t:Q(0),w:Q(2)},{t:Q(1),w:Q(-1)}];
  const negative=sum(signed.map(a=>mul(a.w,a.t)));
  check(eq(negative,Q(-1)),"signed functional detected");
  return {scope:"exact rational synthetic Bernstein measures; not an RH test",models:models.length,mass,nonneg,difference,factorial,secondMoment,resolventBounds,negativeControls:1,maxGrid:32};
}
console.log(JSON.stringify(auditBernstein(), null, 2));
