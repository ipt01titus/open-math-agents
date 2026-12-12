"use strict";
// Node.js, no dependencies. All rational arithmetic uses BigInt.
// With --certificates, print the actual Farey bounds as decimal integers.
function insist(test, message) {
  if (!test) throw new Error(message);
}
function gcd(a, b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b) { const r = a % b; a = b; b = r; }
  return a;
}
const E = 1024, M = 1040, K = 1n << BigInt(E), H = 1n << BigInt(M);
const limitR = 55 + M + 2;
insist(H / 2n > (K + 1n) * BigInt(M + 5), "gap bound at H");


// Overestimate all negative signed inputs at -1. In integer mode, enumerate
// only paths whose normalized slope stays integral. This is necessary before
// a reset at -1. Nonnegative inputs need only be enumerated when an addition
// immediately sends them negative, which gives a finite range.
function negativeAtMinusOne(R, integerMode) {
  const B = 8 * (64 - R) + 64;
  let states = new Set();
  for (let x = -B; x < 0; ++x) {
    for (let p = 0; p <= (integerMode ? 6 : 0); ++p) states.add(7*x + p);
  }
  for (let m = -64; m < -1; ++m) {
    const next = new Set();
    for (const key of states) {
      const x = Math.floor(key / 7), p = key - 7*x;
      if (integerMode && x === m*p) continue;
      const g = Number(gcd(BigInt(x), BigInt(m)));
      const y = g === 1 ? x + m + R : x/g;
      const s = integerMode ? (g === 1 ? p+1 : p/g) : 0;
      if (y < 0 && s <= 6 && Number.isInteger(s)) next.add(7*y + s);
    }
    for (let x = 0; x + m + R < 0; ++x) {
      if (gcd(BigInt(x), BigInt(m)) !== 1n) continue;
      if (integerMode) {
        for (let s = 1; s <= 6; ++s) next.add(7*(x+m+R)+s);
      } else next.add(7*(x+m+R));
    }
    states = next;
  }
  return [...states].map(k => { const x = Math.floor(k/7); return [x,k-7*x]; });
}
function verifyOrigin() {
  const exceptions = {4:[-2,-1],5:[-1],7:[-1]};
  const resetCandidates = [];
  for (let R=4; R<=28; ++R) {
    const values = negativeAtMinusOne(R,false).map(v=>v[0]).sort((a,b)=>a-b);
    insist(JSON.stringify(values) === JSON.stringify(exceptions[R] || []), "negative values");
    for (const [x,p] of negativeAtMinusOne(R,true))
      if (x === -p) resetCandidates.push([R,p]);
  }
  insist(JSON.stringify(resetCandidates) === "[[4,2]]", "possible -1 resets");
}

// Find a candidate simple fraction in a closed interval. Its use for
// exclusion is certified separately by checking its two Farey parents.
function simpleFraction(a,b,c,d) {
  const quotient = [];
  for (;;) {
    const u = a/b, v = c/d;
    if (a%b === 0n || u !== v) {
      let p=(a+b-1n)/b, q=1n;
      for(let j=quotient.length-1;j>=0;--j) [p,q]=[quotient[j]*p+q,p];
      return [p,q];
    }
    quotient.push(u);
    [a,b,c,d]=[d,c-v*d,b,a-u*b];
  }
}
function inverse(p,q) {
  let a=p,b=q,u=1n,v=0n;
  while(b) {
    const t=a/b;
    [a,b]=[b,a-t*b]; [u,v]=[v,u-t*v];
  }
  insist(a===1n,"fraction must be reduced");
  return (u%q+q)%q;
}
function fareyCertificate(A,G) {
  const [p,q]=simpleFraction(A,G,A+6n,G);
  if(q<=H) return null;
  const b=inverse(p,q), a=(b*p-1n)/q, c=p-a, d=q-b;
  // Every rational strictly between a/b and c/d has denominator >=b+d.
  insist(b>0n && d>0n && b*c-a*d===1n && b+d>H,"Farey neighbors");
  insist(a*G<b*A && (A+6n)*d<c*G,"strict enclosure of whole interval");
  return [a,b,c,d].map(String);
}
// Before the first positive reset the signed input follows the ordinary
// value recurrence, and its slope has the form (s1+A)/G.
function firstCandidates(R,seed) {
  let x=BigInt(seed), A=0n, G=1n;
  const hits=[];
  for(let m=1;m<=10000;++m) {
    const n=BigInt(m), u=G*x-n*A; // if aligned, u=m*s1
    if(0n<=u && u<=6n*n && (R<8 || (u>0n && BigInt(R-1)*u<=6n*n))) {
      const value=x/gcd(x,n);
      insist(value>0n && value<=6n*n, "candidate numerator");
      hits.push([R,m,Number(value)]);
    }
    if(m%8===0 && G>H*H) {
      const bracket=fareyCertificate(A,G);
      if(bracket) return {R,seed,m,bracket,hits};
    }
    const g=gcd(x,n);
    if(g===1n) { x+=n+BigInt(R); A+=G; }
    else { x/=g; G*=g; }
  }
  throw new Error("no denominator certificate within the computation budget");
}
// Continue a fixed reset until an alignment or a denominator too large
// for the proposed next reset. Reduce the slope exactly on every division.
function nextCandidate(R,J,C) {
  let p=0n,q=1n,x=BigInt(C);
  for(let m=J+1;m<=J+10000;++m) {
    const n=BigInt(m);
    if(x*q===n*p) {
      insist(p<=6n*n && p>0n,"continuation numerator");
      return {m,reset:Number(p)};
    }
    const g=gcd(x,n);
    if(g===1n) { x+=n+BigInt(R); p+=q; }
    else { x/=g; const e=gcd(p,g); p/=e; q*=g/e; }
    if(p>6n*q) return {m,stop:"slope"};
    if(q>H) return {m,stop:"denominator"};
  }
  throw new Error("continuation inconclusive");
}
function run(full=false) {
  verifyOrigin();
  const records=[], continuations=new Map();
  let hitCount=0, maximumPrefix=0, maximumContinuation=0, totalPrefix=0;
  for(let R=4;R<=limitR;++R) for(const seed of R===4?[1,5]:[1]) {
    const row=firstCandidates(R,seed);
    records.push(row); maximumPrefix=Math.max(maximumPrefix,row.m); totalPrefix+=row.m;
    for(const [offset,J,C] of row.hits) {
      ++hitCount;
      let j=J,c=C;const seen=new Set();
      for(;;) {
        const key=[offset,j,c].join("/");
        insist(!seen.has(key) && BigInt(j)<H/2n,"continuation cycle or large reset");
        seen.add(key);
        if(!continuations.has(key)) continuations.set(key,nextCandidate(offset,j,c));
        const result=continuations.get(key);
        maximumContinuation=Math.max(maximumContinuation,result.m);
        if(result.stop) break;
        j=result.m; c=result.reset;
      }
    }
  }
  const summary={additionExponent:E,modulusExponent:M,offsets:[4,limitR],
    prefixes:records.length,maximumPrefix,totalPrefix,candidateFirstResets:hitCount,
    distinctContinuationStates:continuations.size,maximumContinuation,
    continuationResets:[...continuations].filter(v=>v[1].reset!==undefined)};
  if(full) return {summary,records,continuations:[...continuations]};
  return summary;
}

console.log(JSON.stringify(run(process.argv.includes('--certificates')), null, 2));
