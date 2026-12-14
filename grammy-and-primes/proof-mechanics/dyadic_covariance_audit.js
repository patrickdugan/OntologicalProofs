"use strict";

function auditDyadicCovariance(){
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
  // The scale S, directed log intervals, and exact sieve are identical
  // to GAP-DEC-15. Work with independent triangular-window sums and
  // piecewise-linear integrals of the cumulative discrepancy.
  const sq=x=>x*x, abs=x=>x<0n?-x:x;
  function sqInterval(a,b){
    assert(a<=b,"ordered square interval");
    const aa=sq(a),bb=sq(b);
    return [a<=0n&&b>=0n?0n:(aa<bb?aa:bb),aa>bb?aa:bb];
  }
  const nuLo=Array(N).fill(-S),nuHi=Array(N).fill(-S);
  for(let n=2;n<N;n++)if(primePower[n]){
    const [a,b]=logs.get(primePower[n]);nuLo[n]=a-S;nuHi[n]=b-S;
  }
  const dLo=Array(N).fill(0n),dHi=Array(N).fill(0n);
  const prefixLo=Array(N+1).fill(0n),prefixHi=Array(N+1).fill(0n);
  let a=0n,b=0n;
  for(let n=1;n<N;n++){
    a+=nuLo[n];b+=nuHi[n];dLo[n]=a;dHi[n]=b;
    prefixLo[n+1]=prefixLo[n]+a;
    prefixHi[n+1]=prefixHi[n]+b;
  }
  function integralInterval(a,b){
    const [lo,hi]=sqInterval(a-S/2n,b-S/2n);
    return [3n*lo+S*S/4n,3n*hi+S*S/4n];
  }
  function fmt(x,den,up){
    let y=x*100000000n;
    let q=y/den,rem=y%den;
    if(rem!==0n){
      if(up&&y>0n)q++;
      if(!up&&y<0n)q--;
    }
    return q.toString();
  }
  function interval(a,b,den){
    assert(a<=b,"ordered output interval");
    return {lo:a.toString(),hi:b.toString(),den:den.toString(),
      decimalLower8:fmt(a,den,false),decimalUpper8:fmt(b,den,true)};
  }
  let triangleChecks=0,pairChecks=0,parsevalChecks=0,overlapChecks=0,scaleCount=0;
  const shells=[],prefixes=[];
  const windows=[];
  for(let j=0;j<J;j++)windows.push({kind:"shell",j,X:2**j,L:2**j,R:2**(j+1)});
  for(let j=0;j<=J;j++)windows.push({kind:"prefix",j,X:2**j,L:0,R:2**j});
  for(const {kind,j,X,L,R} of windows){
    const xb=BigInt(X);
    const den=12n*S*S*xb**3n;
    const res=S*S*xb*xb;
    const m0=prefixLo[R]-prefixLo[L]-xb*S/2n;
    const m1=prefixHi[R]-prefixHi[L]-xb*S/2n;
    const [ml,mh]=sqInterval(m0,m1);
    const M0=12n*ml,M1=12n*mh;
    let B0=0n,B1=0n,Bsur=0n,BsurHi=0n;
    for(let n=L;n<R;n++){
      const [lo,hi]=integralInterval(dLo[n],dHi[n]);
      B0+=4n*xb*lo;B1+=4n*xb*hi;
      Bsur+=4n*xb*(3n*sq(dLo[n]-S/2n)+S*S/4n);
      BsurHi+=4n*xb*(3n*sq(dHi[n]-S/2n)+S*S/4n);
    }
    let H0=0n,H1=0n,D0=0n,D1=0n,Hsur=0n,HsurHi=0n;
    const levels=[];
    for(let h=2;h<=X;h*=2){
      const scale=12n*xb/BigInt(h);
      let lh=0n,uh=0n,ld=0n,ud=0n,cs=0n;
      for(let start=L;start<R;start+=h){
        const mid=start+h/2,end=start+h;
        let g0=0n,g1=0n,di0=0n,di1=0n,diagSur=0n,pairSur=0n;
        for(let m=start+1;m<end;m++){
          const w=BigInt(Math.min(m-start,end-m));
          const u=w*nuLo[m],v=w*nuHi[m];
          const [dl,dh]=sqInterval(u,v);
          di0+=dl;di1+=dh;
          pairSur+=2n*g0*u;diagSur+=u*u;
          g0+=u;g1+=v;
        }
        const e0=prefixLo[end]-2n*prefixLo[mid]+prefixLo[start];
        const e1=prefixHi[end]-2n*prefixHi[mid]+prefixHi[start];
        assert(g0===e0&&g1===e1,"triangle equals difference of half integrals");
        triangleChecks+=2;
        assert(g0*g0===diagSur+pairSur,"direct streamed cross-term identity");
        pairChecks++;
        const [gl,gh]=sqInterval(g0,g1);
        lh+=scale*gl;uh+=scale*gh;
        ld+=scale*di0;ud+=scale*di1;
        cs+=scale*pairSur;
        Hsur+=scale*g0*g0;HsurHi+=scale*g1*g1;
      }
      H0+=lh;H1+=uh;D0+=ld;D1+=ud;
      levels.push({blockLength:h,blocks:X/h,haar:interval(lh,uh,den),
        diagonal:interval(ld,ud,den),covariance:interval(lh-ud,uh-ld,den),
        covarianceSign:uh<ld?"negative":lh>ud?"positive":"unresolved",
        surrogateCrossNumerator:cs.toString()});
      scaleCount++;
    }
    assert(Bsur===12n*m0*m0+Hsur+res,"lower-log surrogate Parseval");
    assert(BsurHi===12n*m1*m1+HsurHi+res,"upper-log surrogate Parseval");
    parsevalChecks+=2;
    const reconstructed0=M0+H0+res,reconstructed1=M1+H1+res;
    assert(reconstructed0<=B1&&B0<=reconstructed1,"direct and Haar enclosures overlap");
    overlapChecks++;
    const C0=H0-D1,C1=H1-D0;
    const row={j,X,L,R,energy:interval(B0,B1,den),mean:interval(M0,M1,den),
      haar:interval(H0,H1,den),diagonal:interval(D0,D1,den),
      covariance:interval(C0,C1,den),unitResidual:interval(res,res,den),
      reconstructed:interval(reconstructed0,reconstructed1,den),
      covarianceSign:C1<0n?"negative":C0>0n?"positive":"unresolved"};
    if(kind==="shell")shells.push({...row,levels});
    else prefixes.push({...row,negativeLevels:levels.filter(x=>x.covarianceSign==="negative").length,
      root:levels.at(-1)||null});
  }
  return {scope:"actual finite prime discrepancy, directed integer log enclosures and exact dyadic Haar covariance; no infinite bound or RH certificate",scale:S.toString(),atanhTerms:terms,N,primes,primePowers:powers,sieveControls,logControls,triangleChecks,pairChecks,parsevalChecks,overlapChecks,scaleCount,totalChecks:sieveControls+logControls+triangleChecks+pairChecks+parsevalChecks+overlapChecks,shells,prefixes};
}
console.log(JSON.stringify(auditDyadicCovariance(),null,2));
