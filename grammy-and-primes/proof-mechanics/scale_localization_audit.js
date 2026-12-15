"use strict";

function auditScaleLocalization(){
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
  const sq=x=>x*x, abs=x=>x<0n?-x:x;
  function squareInterval(a,b){
    assert(a<=b,"ordered interval");
    const u=a*a,v=b*b;
    return [a<=0n&&b>=0n?0n:(u<v?u:v),u>v?u:v];
  }
  const nuLo=Array(N).fill(-S),nuHi=Array(N).fill(-S);
  for(let n=2;n<N;n++)if(primePower[n]){
    const [a,b]=logs.get(primePower[n]);nuLo[n]=a-S;nuHi[n]=b-S;
  }
  // n=0 has no von Mangoldt jump. In prefix mass budgets use 0 there.
  nuLo[0]=0n;nuHi[0]=0n;
  const mLo=Array(N+1).fill(0n),mHi=Array(N+1).fill(0n);
  const preDLo=Array(N+1).fill(0n),preDHi=Array(N+1).fill(0n);
  let dlo=0n,dhi=0n;
  for(let n=0;n<N;n++){
    const [l,u]=squareInterval(nuLo[n],nuHi[n]);
    mLo[n+1]=mLo[n]+l;mHi[n+1]=mHi[n]+u;
    dlo+=nuLo[n];dhi+=nuHi[n];
    preDLo[n+1]=preDLo[n]+dlo;preDHi[n+1]=preDHi[n]+dhi;
  }
  const ceil=(a,b)=>(a+b-1n)/b;
  function out(lo,hi,den){
    assert(0n<=lo&&lo<=hi&&den>0n,"nonnegative enclosure");
    return {lo:lo.toString(),hi:hi.toString(),den:den.toString(),
      lower8:(lo*100000000n/den).toString(),upper8:ceil(hi*100000000n,den).toString()};
  }
  let weightChecks=0,triangleChecks=0,cauchyChecks=0,scaleChecks=0,localizationChecks=0;
  const windows=[];
  for(let j=0;j<J;j++)windows.push({kind:"shell",j,X:2**j,L:2**j,R:2**(j+1)});
  for(let j=0;j<=J;j++)windows.push({kind:"prefix",j,X:2**j,L:0,R:2**j});
  const measured=[];
  for(const {kind,j,X,L,R} of windows){
    const xb=BigInt(X),H=2**Math.floor(j/2),den=12n*S*S*xb**3n;
    const Mlo=mLo[R]-mLo[L],Mhi=mHi[R]-mHi[L];
    let fineLo=0n,fineHi=0n,coarseLo=0n,coarseHi=0n,budgetCoeff=0n,coarseCount=0;
    const levels=[];
    for(let h=2;h<=X;h*=2){
      const hb=BigInt(h),factor=12n*xb/hb;
      let lsum=0n,usum=0n;
      for(let a=L;a<R;a+=h){
        let w2=0n,l=0n,u=0n,diagL=0n,diagU=0n;
        for(let k=1;k<h;k++){
          const w=BigInt(Math.min(k,h-k)),v0=nuLo[a+k],v1=nuHi[a+k];
          w2+=w*w;l+=w*v0;u+=w*v1;diagL+=v0*v0;diagU+=v1*v1;
        }
        assert(12n*w2===hb*(hb*hb+2n),"exact triangular squared-weight mass");weightChecks++;
        const mid=a+h/2,end=a+h;
        assert(l===preDLo[end]-2n*preDLo[mid]+preDLo[a]&&
          u===preDHi[end]-2n*preDHi[mid]+preDHi[a],"independent half-integral identities");triangleChecks+=2;
        assert(l*l<=w2*diagL&&u*u<=w2*diagU,"surrogate weighted Cauchy-Schwarz");cauchyChecks+=2;
        const [sl,su]=squareInterval(l,u);
        lsum+=factor*sl;usum+=factor*su;
      }
      const scaleBudget=xb*(hb*hb+2n)*Mhi;
      assert(usum<=scaleBudget,"directed scale energy bound");scaleChecks++;
      if(h<=H){fineLo+=lsum;fineHi+=usum;budgetCoeff+=hb*hb+2n}
      else{coarseLo+=lsum;coarseHi+=usum;coarseCount++}
      levels.push({h,energy:out(lsum,usum,den),bound:out(0n,scaleBudget,den)});
    }
    const fineBound=xb*budgetCoeff*Mhi;
    assert(fineHi<=fineBound,"fine geometric budget");localizationChecks++;
    assert(budgetCoeff<=2n*BigInt(H)**2n,"elementary sum bound");localizationChecks++;
    measured.push({kind,j,X,L,R,H,coarseCount,
      squareMass:out(Mlo,Mhi,S*S),fine:out(fineLo,fineHi,den),
      coarse:out(coarseLo,coarseHi,den),fineBudget:out(0n,fineBound,den),
      totalHaar:out(fineLo+coarseLo,fineHi+coarseHi,den),levels});
  }
  // PNT-like synthetic counting measures. Within a dyadic shell,
  // spikes occur at the end of packets of power-of-two length P.
  // Run signs multiply each spike by 1 +/- 1/j.
  // Equal multisets of aligned fine blocks conceal radically different
  // coarse cumulative discrepancy, despite nonnegative jumps and the
  // same mean and second moment of the centered increments.
  let modelChecks=0,fineEqualityChecks=0;
  const synthetic=[];
  function model(j,X,P,run,H){
    const jb=BigInt(j),pb=BigInt(P),xb=BigInt(X);
    const sign=[1n,-1n,-1n,1n],nu=Array(X+1).fill(0n);
    let d=0n,sumD=0n,energy=0n,mass=0n,maxD=0n;
    for(let n=0;n<X;n++){
      sumD+=d;energy+=3n*d*d-3n*jb*d+jb*jb;
      const k=n+1,sg=sign[Math.floor(n/run)%4];
      const step=k%P===0?pb*(jb+sg)-jb:-jb;
      assert(step+jb>=0n&&step+jb<=2n*pb*jb,"nonnegative logarithmic-size jumps");modelChecks++;
      nu[k]=step;mass+=step*step;d+=step;
      if(abs(d)>maxD)maxD=abs(d);
    }
    assert(d===0n,"exact endpoint balance");
    assert(2n*sumD===(1n-pb)*jb*xb,"exact anchored shell mean");
    const pred=xb*(2n*BigInt(run)**2n+pb*pb+2n*pb*pb*jb*jb);
    assert(2n*energy===pred,"independent packet energy formula");
    assert(mass===xb*(jb*jb*(pb-1n)+pb),"exact centered second moment");
    modelChecks+=4;
    const fine=[];
    for(let h=2;h<=H;h*=2){
      let ss=0n,diag=0n;
      for(let a=0;a<X;a+=h){
        let z=0n;
        for(let k=1;k<h;k++){
          const w=BigInt(Math.min(k,h-k)),v=w*nu[a+k];
          z+=v;diag+=v*v;
        }
        ss+=z*z;
      }
      fine.push({h,square:ss.toString(),diag:diag.toString(),covariance:(ss-diag).toString()});
    }
    return {run,endpoint:d.toString(),meanNumerator:(-pb).toString(),meanDenominator:"2",
      squareMass:out(mass,mass,jb*jb),
      energy:out(energy,energy,3n*jb*jb*xb*xb),maxBoundaryDiscrepancy:out(maxD,maxD,jb),fine};
  }
  for(let j=4;j<=18;j++){
    const X=2**j,P=2**Math.floor(Math.log2(j)),H=2**Math.floor(j/2);
    assert(X%(4*H)===0&&H%P===0,"aligned packet/run lengths");modelChecks++;
    const short=model(j,X,P,H,H),long=model(j,X,P,X/4,H);
    assert(short.fine.length===long.fine.length,"same levels");
    for(let i=0;i<short.fine.length;i++){
      assert(JSON.stringify(short.fine[i])===JSON.stringify(long.fine[i]),"identical fine aggregate moments");
      fineEqualityChecks++;
    }
    assert(JSON.stringify(short.squareMass)===JSON.stringify(long.squareMass),"identical total second mass");modelChecks++;
    synthetic.push({j,X,P,H,short,long});
  }
  return {scope:"finite actual prime Haar localization with directed rational enclosures; separate synthetic nonnegative counting measures, not zeta data or proof of RH",
    scale:S.toString(),atanhTerms:terms,N,primes,primePowers:powers,
    sieveControls,logControls,weightChecks,triangleChecks,cauchyChecks,scaleChecks,localizationChecks,modelChecks,fineEqualityChecks,
    totalChecks:sieveControls+logControls+weightChecks+triangleChecks+cauchyChecks+scaleChecks+localizationChecks+modelChecks+fineEqualityChecks,
    measured,synthetic};
}
console.log(JSON.stringify(auditScaleLocalization(),null,2));
