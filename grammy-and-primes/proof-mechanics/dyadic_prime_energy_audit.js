"use strict";

function auditDyadicEnergy(){
  "use strict";
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const S=1n<<64n,terms=24,J=18,N=2**J;
  const ceilDiv=(a,b)=>(a+b-1n)/b;
  // For 0<=u/v<=1/3, log((1+z)/(1-z))=2 sum z^(2k+1)/(2k+1).
  // Directed fixed-point division bounds each term. The omitted terms
  // have a geometric majorant. The result is an integer interval.
  function logRatio(u,v){
    assert(0n<=u&&3n*u<=v&&v>0n,"atanh ratio domain");
    let un=u,vn=v,lo=0n,hi=0n;
    const u2=u*u,v2=v*v;
    for(let k=0;k<terms;k++){
      const num=2n*S*un,den=BigInt(2*k+1)*vn;
      lo+=num/den;hi+=ceilDiv(num,den);
      un*=u2;vn*=v2;
    }
    const num=2n*S*un*v2,den=BigInt(2*terms+1)*vn*(v2-u2);
    hi+=ceilDiv(num,den);
    return [lo,hi];
  }
  const log2=logRatio(1n,3n);
  function logInt(n){
    assert(Number.isSafeInteger(n)&&n>=1,"log integer domain");
    let k=0,m=1;while(2*m<=n){m*=2;k++}
    const [lo,hi]=logRatio(BigInt(n-m),BigInt(n+m));
    return [BigInt(k)*log2[0]+lo,BigInt(k)*log2[1]+hi];
  }
  const spf=new Uint32Array(N);
  for(let p=2;p<N;p++){
    if(spf[p]===0){spf[p]=p;for(let m=p*p;m<N;m+=p)if(spf[m]===0)spf[m]=p}
  }
  const primePower=new Uint32Array(N);
  let primes=0,powers=0;
  const logs=new Map();
  for(let p=2;p<N;p++)if(spf[p]===p){
    primes++;logs.set(p,logInt(p));
    for(let k=p;k<N;k*=p){assert(primePower[k]===0,"duplicate prime power");primePower[k]=p;powers++;if(k>(N-1)/p)break;}
  }
  let sieveControls=0;
  for(let n=2;n<N;n++){
    const p=spf[n];let m=n;while(m%p===0)m/=p;
    assert(primePower[n]===(m===1?p:0),"prime power sieve parity");sieveControls++;
  }
  let logControls=0;
  for(let a=1;a<=32;a++)for(let b=1;b<=32;b++){
    const l=logInt(a),r=logInt(b),p=logInt(a*b);
    assert(l[0]+r[0]<=p[1]&&p[0]<=l[1]+r[1],"log additivity interval");logControls++;
  }
  let psiLo=0n,psiHi=0n;
  const shells=[];
  let integralControls=0,pointCount=0,maxPsiWidth=0n;
  function energyNum(d){return 3n*d*d-3n*S*d+S*S}
  for(let j=0;j<J;j++){
    const L=2**j,R=2*L;
    let low=0n,high=0n,maxErr=0n;
    for(let n=L;n<R;n++){
      if(primePower[n]){
        const [lo,hi]=logs.get(primePower[n]);psiLo+=lo;psiHi+=hi;
      }
      const d0=psiLo-BigInt(n)*S,d1=psiHi-BigInt(n)*S;
      const v0=energyNum(d0),v1=energyNum(d1);
      const upper=v0>v1?v0:v1;
      const lower=d0<=S/2n&&S/2n<=d1?S*S/4n:(v0<v1?v0:v1);
      assert(lower>=0n&&upper>=lower,"integrated square bounds");
      const mid=(d0+d1)/2n;
      assert(lower<=energyNum(mid)&&energyNum(mid)<=upper,"quadratic interior bound");
      integralControls+=2;pointCount++;
      low+=lower;high+=upper;
      for(const v of [d0,d1,d0-S,d1-S]){const a=v<0n?-v:v;if(a>maxErr)maxErr=a;}
      if(psiHi-psiLo>maxPsiWidth)maxPsiWidth=psiHi-psiLo;
    }
    const den=3n*S*S*BigInt(L)*BigInt(L);
    const approx=Number((low+high)/2n)/Number(den);
    const loScaled=low*100000000n/den,hiScaled=ceilDiv(high*100000000n,den);
    const condNum=3n*BigInt(j+1)**4n*7n**4n;
    const condDen=128n*9n*10n**4n;
    const insideConditionalCeiling=j>=7?high*condDen<=condNum*den:null;
    shells.push({j,L,R,lowerNumerator:low.toString(),upperNumerator:high.toString(),denominator:den.toString(),displayLower8:loScaled.toString(),displayUpper8:hiScaled.toString(),approxEnergy:approx,maxAbsEUpperScaled:maxErr.toString(),conditionalRationalCeiling:j>=7?`${condNum}/${condDen}`:null,insideConditionalCeiling});
  }
  assert(10n*log2[1]<7n*S,"log 2 rational upper bound");
  assert(pointCount===N-1,"shell partition");
  return {scope:"actual prime-power sieve and directed integer log enclosures on finite dyadic shells; no infinite envelope or RH certificate",scale:S.toString(),atanhTerms:terms,N,primes,primePowers:powers,pointCount,maxPsiWidthScaled:maxPsiWidth.toString(),sieveControls,logControls,integralControls,totalChecks:sieveControls+logControls+integralControls+2,shells};
}
console.log(JSON.stringify(auditDyadicEnergy(), null, 2));
