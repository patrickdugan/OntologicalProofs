"use strict";

function auditCyclotomic() {
  const check=(x,msg)=>{if(!x) throw Error(msg)};
  const mod=(a,p)=>((a%p)+p)%p;
  const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
  const conductors=[3,5,7,11,13];
  function rank(M,p) {
    if(!M.length||!M[0].length)return 0;
    const a=M.map(row=>row.map(x=>Number(mod(BigInt(x),BigInt(p)))));
    let r=0;
    for(let j=0;j<a[0].length&&r<a.length;j++){
      let i=r;while(i<a.length&&a[i][j]===0)i++;
      if(i===a.length)continue;
      [a[r],a[i]]=[a[i],a[r]];
      let inv=1;while(mod(inv*a[r][j],p)!==1)inv++;
      a[r]=a[r].map(x=>mod(x*inv,p));
      for(let t=0;t<a.length;t++)if(t!==r){const v=a[t][j];a[t]=a[t].map((x,k)=>mod(x-v*a[r][k],p));}
      r++;
    }return r;
  }
  function det(A) {
    const a=A.map(row=>row.map(BigInt));let den=1n,sign=1n;
    for(let k=0;k<a.length-1;k++){
      let i=k;while(i<a.length&&a[i][k]===0n)i++;
      if(i===a.length)return 0n;
      if(i!==k){[a[k],a[i]]=[a[i],a[k]];sign=-sign;}
      const v=a[k][k];
      for(let i=k+1;i<a.length;i++){
        for(let j=k+1;j<a.length;j++){
          const num=v*a[i][j]-a[i][k]*a[k][j];
          check(num%den===0n,"exact Bareiss division");a[i][j]=num/den;
        }a[i][k]=0n;
      }den=v;
    }return sign*(a.length?a.at(-1).at(-1):1n);
  }
  function root(l,k){
    k=mod(k,l);return Array.from({length:l-1},(_,i)=>k===l-1?-1n:(i===k?1n:0n));
  }
  const sub=(a,b)=>a.map((v,i)=>v-b[i]);
  const scale=(a,c)=>a.map(v=>c*v);
  const trans=a=>a[0].map((_,i)=>a.map(row=>row[i]));
  function mul(l,a,b){
    const c=Array(l-1).fill(0n);
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){
      const k=(i+j)%l, v=a[i]*b[j];
      if(k===l-1)for(let u=0;u<l-1;u++)c[u]-=v;else c[k]+=v;
    }return c;
  }
  const multiplicationMatrix=(l,a)=>trans(Array.from({length:l-1},(_,j)=>mul(l,a,root(l,j))));
  function valuation(n,p){
    if(n===0n)throw Error("zero has no finite valuation");
    let e=0;const q=BigInt(p);while(n%q===0n){e++;n/=q;}return e;
  }
  const kron=(a,b)=>a.flatMap(row=>b.map(br=>row.flatMap(x=>br.map(y=>x*y))));
  const pow=(x,k,p)=>{let r=1;for(let i=0;i<k;i++)r=mod(r*x,p);return r};
  const evaluate=(a,w,p)=>a.reduce((z,v,i)=>mod(z+Number(mod(v,BigInt(p)))*pow(w,i,p),p),0);
  let rootRankChecks=0, pairNormChecks=0, localRankChecks=0, splitCharacterChecks=0, fullFourierChecks=0, tagBudgetChecks=0, ramificationControls=0,tensorChecks=0;
  const byConductor=[];
  for(const l of conductors){
    const start={l,splitPrimes:0,pairs:0};
    for(let k=2;k<=l;k++){
      const D=trans(Array.from({length:k-1},(_,i)=>sub(root(l,i+1),root(l,0))));
      for(const p of primes){
        const expected=k-1-(k===l&&p===l?1:0);
        check(rank(D,p)===expected,"augmentation embedding rank");rootRankChecks++;
      }
      if(k===l){check(det(D)===BigInt(l)||det(D)===-BigInt(l),"full conductor index");ramificationControls++;}
    }
    const split=primes.filter(p=>p%l===1);
    for(const p of split){
      start.splitPrimes++;
      const w=Array.from({length:p-2},(_,i)=>i+2).filter(x=>pow(x,l,p)===1);
      check(w.length===l-1,"primitive roots count");
      const E=w.map(x=>Array.from({length:l-1},(_,j)=>pow(x,j,p)));
      check(rank(E,p)===l-1,"full character evaluation rank");fullFourierChecks++;
      for(let a=0;a<l;a++)for(let b=a+1;b<l;b++)for(const z of w){
        check(evaluate(sub(root(l,a),root(l,b)),z,p)!==0,"split character separates labels");splitCharacterChecks++;
      }
    }
    for(let a=0;a<l;a++)for(let b=a+1;b<l;b++){
      const d=sub(root(l,a),root(l,b)),M=multiplicationMatrix(l,d),N=det(M);
      check(N===BigInt(l),"pair norm");pairNormChecks++;start.pairs++;
      for(const p of primes){
        check(rank(M,p)===l-1-(p===l?1:0),"local multiplication rank");localRankChecks++;
        check(d.some(v=>mod(v,BigInt(p))!==0n),"contrast vector survives all primes");localRankChecks++;
      }
    }
    const d=sub(root(l,0),root(l,1));let P=1n;
    for(const p of [2,5,7,11,19,23]){
      P*=BigInt(p);
      const M=multiplicationMatrix(l,scale(d,P)),N=det(M);
      check(N===BigInt(l)*P**BigInt(l-1),"tag norm equality");tagBudgetChecks++;
      check(rank(M,17)===l-1,"auxiliary q survives");tagBudgetChecks++;
      let rebuild=1n;
      for(const v of primes){
        const want=(v===l?1:0)+(l-1)*valuation(P,v);
        check(valuation(N,v)===want,"exact local valuation cost");tagBudgetChecks++;
        rebuild*=BigInt(v)**BigInt(want);
      }
      check(rebuild===N,"exact product formula");tagBudgetChecks++;
    }
    byConductor.push(start);
  }
  for(const a of [3,5,7])for(const b of [3,5,7]){
    const A=multiplicationMatrix(a,sub(root(a,0),root(a,1))),B=multiplicationMatrix(b,sub(root(b,0),root(b,1)));
    const K=kron(A,B),N=det(K);
    check(N===BigInt(a)**BigInt(b-1)*BigInt(b)**BigInt(a-1),"tensor norm budget");tensorChecks++;
    for(const p of [2,3,5,7,17]){
      check(rank(K,p)===rank(A,p)*rank(B,p),"tensor local rank");tensorChecks++;
    }
  }
  return {scope:"exact finite prime-conductor cyclotomic arithmetic, no zeta-zero test",conductors,primes,byConductor,rootRankChecks,pairNormChecks,localRankChecks,splitCharacterChecks,fullFourierChecks,tagBudgetChecks,ramificationControls,tensorChecks};
}
console.log(JSON.stringify(auditCyclotomic(), null, 2));
