"use strict";

function auditPrimeCayley(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const abs=a=>a<0n?-a:a;
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);assert(b!==0n,"denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
 const zero=Q(0),one=Q(1),add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
 function pow(a,n){let b=one;for(let j=0;j<n;j++)b=mul(a,b);return b}
 function choose(n,k){if(k<0||k>n)return 0n;let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a}
 let fact=[1n];for(let n=1;n<=64;n++)fact[n]=fact[n-1]*BigInt(n);
 let laguerre=0,derivative=0,triangular=0,sector=0,highOrdinate=0;
 for(const x of [Q(0),Q(1,7),Q(1,2),Q(1),Q(2),Q(3),Q(5),Q(8),Q(15,2),Q(20),Q(30),Q(-3,2)]){
  const b=[one,x];
  for(let n=1;n<64;n++)b[n+1]=div(sub(mul(sub(x,Q(2*n)),b[n]),mul(Q(n-1),b[n-1])),Q(n+1));
  for(let n=1;n<=64;n++){
   let c=zero;
   for(let j=1;j<=n;j++)c=add(c,mul(pow(x,j),Q(((n-j)%2?-1n:1n)*choose(n-1,j-1),fact[j])));
   assert(eq(b[n],c),"exponential composition coefficient");laguerre++;
  }
  // (1+r)^2 (d/dr) exp(x*r/(1+r)) = x exp(x*r/(1+r)).
  for(let n=0;n<64;n++){
   const c=add(add(mul(Q(n+1),b[n+1]),mul(Q(2*n),b[n])),n?mul(Q(n-1),b[n-1]):zero);
   assert(eq(c,mul(x,b[n])),"formal ODE");derivative++;
  }
 }
 // Shifted Chebyshev monomial coefficient 1-norm is T_n(3).
 let p=[[1n],[-1n,2n]],t=[1n,3n];
 for(let n=1;n<64;n++){
  const c=Array(p[n].length+1).fill(0n);
  p[n].forEach((a,k)=>{c[k]-=2n*a;c[k+1]+=4n*a});p[n-1].forEach((a,k)=>c[k]-=a);p.push(c);t.push(6n*t[n]-t[n-1]);
 }
 for(let n=0;n<=64;n++){assert(p[n].reduce((a,c)=>a+abs(c),0n)===t[n],"Chebyshev error amplification");triangular++}
 for(const d of [Q(-1,2),Q(-1,3),Q(0),Q(1,5),Q(1,3),Q(1,2)])
 for(const g of [Q(0),Q(1,4),Q(1,2),Q(1),Q(2),Q(8),Q(100),Q(1000)]){
  const re=add(sub(one,pow(d,2)),pow(g,2)),im=mul(Q(2),mul(d,g));
  // |b| <= (2/sqrt(3))*Re b is equivalent to 3 im^2 <= re^2.
  assert(le(mul(Q(3),pow(im,2)),pow(re,2)),"critical-strip weight sector");sector++;
  const q2=div(add(pow(add(one,d),2),pow(g,2)),add(pow(sub(one,d),2),pow(g,2)));
  for(const H of [Q(0),Q(1,2),Q(1),Q(2),Q(8),Q(100)]){
   if(!le(H,g))continue;
   const L2=div(add(pow(H,2),Q(9,4)),add(pow(H,2),Q(1,4)));
   assert(le(q2,L2)&&le(div(one,q2),L2),"certified-band radius bound");highOrdinate++;
  }
 }
 const bounds=[];
 // Illustrative floating evaluation of proved analytic upper bounds, n >= 1.
 // Search a fixed mesh; these are not certified interval calculations.
 for(const N of [1e6,1e12])for(const n of [1,4,8,16,32]){
   const L=Math.log(N);
   let raw={log:Infinity,r:0},comp={log:Infinity,r:0};
   for(let j=1;j<10000;j++){
     const r=j/10000,eta=(1-r)/(1+r),s=.5+eta;
     if(s>1){const a=s-1,v=-n*Math.log(r)-Math.log(4)-a*L+Math.log(L/a+1/(a*a));if(v<raw.log)raw={log:v,r}}
     const S=.5+1/eta;
     const v=-n*Math.log(r)+Math.log(S/(32*Math.PI))-eta*L+Math.log(L*L/eta+2*L/(eta*eta)+2/(eta**3));if(v<comp.log)comp={log:v,r};
   }
   bounds.push({N,n,rawRadius:raw.r,rawBound:Math.exp(raw.log).toExponential(8),conditionalCompensatedRadius:comp.r,conditionalCompensatedBound:Math.exp(comp.log).toExponential(8)});
 }
 return {scope:"exact algebraic synthetic tests; floating evaluation of written upper bounds is illustrative only; compensated bound assumes RH",checks:{laguerre,derivative,triangular,sector,highOrdinate},total:laguerre+derivative+triangular+sector+highOrdinate,largestChebyshevCoefficientOneNorm:t[64].toString(),bounds};
}
console.log(JSON.stringify(auditPrimeCayley(), null, 2));
