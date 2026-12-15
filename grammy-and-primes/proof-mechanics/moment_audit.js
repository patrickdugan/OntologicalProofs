"use strict";

function auditMoments(){
  const ok=(b,m)=>{if(!b)throw Error(m)};
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
  const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);ok(d!==0n,"zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]};
  const qa=(x,y)=>Q(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
  const qn=x=>[-x[0],x[1]], qs=(x,y)=>qa(x,qn(y));
  const qm=(x,y)=>Q(x[0]*y[0],x[1]*y[1]), qd=(x,y)=>Q(x[0]*y[1],x[1]*y[0]);
  const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
  const C=(a=0,b=0)=>[Array.isArray(a)?a:Q(a),Array.isArray(b)?b:Q(b)];
  const ca=(x,y)=>[qa(x[0],y[0]),qa(x[1],y[1])], cn=x=>[qn(x[0]),qn(x[1])], cs=(x,y)=>ca(x,cn(y));
  const cm=(x,y)=>[qs(qm(x[0],y[0]),qm(x[1],y[1])),qa(qm(x[0],y[1]),qm(x[1],y[0]))];
  const conj=x=>[x[0],qn(x[1])];
  const cd=(x,y)=>{const norm=qa(qm(y[0],y[0]),qm(y[1],y[1]));return cm(x,[qd(y[0],norm),qd(qn(y[1]),norm)])};
  const ce=(x,y)=>eq(x[0],y[0])&&eq(x[1],y[1]);
  const real=x=>{ok(x[1][0]===0n,"not real");return x[0]};
  const pp=(x,k)=>{let p=C(1);for(let i=0;i<k;i++)p=cm(p,x);return p};
  const zero=C(),one=C(1);
  function padd(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>ca(a[i]??zero,b[i]??zero))}
  function pmul(a,b){const c=Array.from({length:a.length+b.length-1},()=>zero);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=ca(c[i+j],cm(a[i],b[j]));return c}
  const scale=(a,s)=>a.map(x=>cm(x,s));
  const peval=(p,x)=>p.reduceRight((s,c)=>ca(cm(s,x),c),zero);
  function lagrange(s,values){
    let p=[zero];
    for(let i=0;i<s.length;i++){
      if(ce(values[i],zero))continue;
      let l=[one],den=one;
      for(let j=0;j<s.length;j++)if(i!==j){l=pmul(l,[cn(s[j].z),one]);den=cm(den,cs(s[i].z,s[j].z))}
      p=padd(p,scale(l,cd(values[i],den)));
    }
    p.forEach(real);
    for(let i=0;i<s.length;i++)ok(ce(peval(p,s[i].z),values[i]),"interpolation");
    return p;
  }
  const mk=(u,m=1)=>({v:cm(u,u),z:cd(one,cs(one,cm(u,u))),m:BigInt(m)});
  const on=(t,m=1)=>mk(C(0,t),m);
  const off=(b,t,m=1)=>mk(C(b,t),m);
  const base=[on(1),on(2,2),on(3),on(4),on(5)];
  const pair=[off(Q(1,4),Q(7,3)),off(Q(-1,4),Q(7,3))];
  const realBad=off(Q(1,3),0);
  const rawMom=(s,n)=>s.reduce((sum,a)=>ca(sum,cm(C(a.m),pp(a.z,n+1))),zero);
  function moments(s,n){const den=rawMom(s,0);ok(real(den)[0]>0n,"normalizer");return Array.from({length:n+1},(_,i)=>real(cd(rawMom(s,i),den)))}
  function gram(s,p,kind){
    const den=rawMom(s,0);
    return real(cd(s.reduce((sum,a)=>{
      const val=peval(p,a.z),l=kind===0?one:kind===1?a.z:cs(one,a.z);
      return ca(sum,cm(cm(C(a.m),a.z),cm(l,cm(val,val))));
    },zero),den));
  }
  function momentForm(ms,p,kind){
    let x=Q(0);
    for(let i=0;i<p.length;i++)for(let j=0;j<p.length;j++){
      const m=kind===0?ms[i+j]:kind===1?ms[i+j+1]:qs(ms[i+j],ms[i+j+1]);
      x=qa(x,qm(qm(real(p[i]),real(p[j])),m));
    }
    return x;
  }
  function det(A){
    let a=A.map(r=>r.slice()),d=Q(1);
    for(let k=0;k<a.length;k++){
      let i=k;while(i<a.length&&a[i][k][0]===0n)i++;
      if(i===a.length)return Q(0);
      if(i!==k){[a[i],a[k]]=[a[k],a[i]];d=qn(d)}
      const p=a[k][k];d=qm(d,p);
      for(let i=k+1;i<a.length;i++){const x=qd(a[i][k],p);for(let j=k+1;j<a.length;j++)a[i][j]=qs(a[i][j],qm(x,a[k][j]));a[i][k]=Q(0)}
    }
    return d;
  }
  function matrix(ms,n,kind){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>kind===0?ms[i+j]:kind===1?ms[i+j+1]:qs(ms[i+j],ms[i+j+1])))}
  // H(1-w)=product(1-v_j-w)^m_j. Use its exact formal logarithmic
  // derivative, not the moment formula, and compare the two.
  function derivativeReplay(s,order){
    let h=[one];for(const a of s){ok(a.m<=10n,"derivative replay size");for(let j=0n;j<a.m;j++)h=pmul(h,[cs(one,a.v),C(-1)])}
    let coeff=[];
    for(let n=0;n<=order;n++){
      let rhs=h[n+1]?cm(C(-(n+1)),h[n+1]):zero;
      for(let i=1;i<=n&&i<h.length;i++)rhs=cs(rhs,cm(h[i],coeff[n-i]));
      coeff.push(cd(rhs,h[0]));
      ok(ce(coeff[n],rawMom(s,n)),"prime-side log-derivative identity");
    }
    return order+1;
  }
  const suites=[base,base.concat(pair),base.concat(realBad),pair,[on(0),on(1)]];
  let derivativeChecks=0,gramChecks=0,psdChecks=0,negativeWitnessChecks=0,interpolationChecks=0;
  for(const s of suites){
    derivativeChecks+=derivativeReplay(s,24);
    const ms=moments(s,20);
    for(let d=0;d<=5;d++)for(let seed=0;seed<12;seed++){
      const p=Array.from({length:d+1},(_,i)=>C(((i+1)*(seed+3)%11)-5));
      for(const k of [0,1,2]){ok(eq(gram(s,p,k),momentForm(ms,p,k)),"quadratic moment identity");gramChecks++}
    }
  }
  const ms=moments(base,20);
  for(let n=1;n<=7;n++)for(const k of [0,1,2]){
    const d=det(matrix(ms,n,k));
    ok(n<=base.length?d[0]>0n:d[0]===0n,"finite support PSD and rank");psdChecks++;
  }
  const mixed=base.concat(pair);
  const values=mixed.map((a,i)=>i===base.length?C(0,1):i===base.length+1?C(0,-1):zero);
  const p=lagrange(mixed,values);interpolationChecks+=mixed.length;
  const witness=gram(mixed,p,0);ok(witness[0]<0n,"off-axis pair negative");negativeWitnessChecks++;
  const s=base.concat(realBad),q=lagrange(s,s.map((a,i)=>i===base.length?one:zero));interpolationChecks+=s.length;
  ok(gram(s,q,0)[0]>0n&&gram(s,q,1)[0]>0n,"real exterior ordinary positivity");negativeWitnessChecks+=2;
  ok(gram(s,q,2)[0]<0n,"upper localizer exterior detection");negativeWitnessChecks++;
  // Hide a fixed off-axis pair by integer multiplicity at the good atoms.
  // This must pass every leading principal minor of each localizer to
  // degree 3, but the isolating polynomial still rejects the pair.
  let hide=base.map(a=>({...a,m:a.m*1000000000000000000n})).concat(pair);
  const hidden=moments(hide,15);
  let hiddenMinorChecks=0;
  for(let n=1;n<=4;n++)for(const k of [0,1,2]){
    ok(det(matrix(hidden,n,k))[0]>0n,"low-order false positive");hiddenMinorChecks++;
  }
  ok(gram(hide,p,0)[0]<0n,"high degree detects hidden pair");negativeWitnessChecks++;
  // A diagonal and doubled representation share all moments, but the
  // cyclic image has dimension k rather than 2k.
  let doubledChecks=0;
  for(let n=0;n<=24;n++){
    const d=base.reduce((sum,a)=>ca(sum,cm(C(a.m),pp(a.z,n+1))),zero);
    const doubled=base.concat(base).reduce((sum,a)=>ca(sum,cm(C(a.m),pp(a.z,n+1))),zero);
    ok(ce(cm(C(2),d),doubled),"doubled numerator");doubledChecks++;
    ok(eq(real(cd(d,rawMom(base,0))),real(cd(doubled,rawMom(base.concat(base),0)))),"same normalized moments");doubledChecks++;
  }
  const frac=x=>`${x[0]}/${x[1]}`;
  return {scope:"synthetic exact rational complex spectra; not a computation of zeta zeros",suites:suites.length,derivativeChecks,gramChecks,psdChecks,negativeWitnessChecks,interpolationChecks,hiddenMinorChecks,doubledChecks,hiddenPairWitnessDegree:p.length-1,exteriorWitnessDegree:q.length-1,offAxisGram:frac(witness),hiddenOffAxisGram:frac(gram(hide,p,0)),exteriorUpperGram:frac(gram(s,q,2))};
}
console.log(JSON.stringify(auditMoments(), null, 2));
