'use strict';
// Node.js 18+. Run: node verify.cjs [first odd offset] [last odd offset].
const Q = 10n**1000n, BITS = 7000, HI = 1n << BigInt(BITS), MASK = HI-1n;
function gcd(a,b) { a=Math.abs(a); while (b) [a,b]=[b,a%b]; return a; }
function bgcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function insist(ok,msg) { if(!ok) throw Error(msg); }

function walk(R,seed) {
  let b=seed, A=1n, U=0n, end=7;
  const rows=[[1,1n,0n]];
  for(let m=1; m<=32771; m++) {
    if(m===end) {
      const d = A===0n ? HI : A & -A;
      rows.push([m,d,U%d]); end=2*m-3;
    }
    if(A!==0n) {
      const g=gcd(b,m);
      if(g===1) { b+=m+R; U=(U+A)&MASK; }
      else { b/=g; A=A*BigInt(g)&MASK; }
    }
  }
  return rows;
}
function certificate(d,U,limit) {
  let a=d,b=U,h=0n,k=1n;
  while(a!==0n) {
    if(h>=0n && (a+6n*h)*limit < d) {
      insist((a-h*U)%d===0n,'invalid Euclidean certificate');
      return true;
    }
    if(b===0n) return false;
    const t=a/b; [a,b]=[b,a%b]; [h,k]=[k,h-t*k];
  }
  return false;
}
function replay(R,b,p,q) {
  for(let m=1; m<=2048; m++) {
    let next=2;
    while(next<m) next*=2;
    if((p===0n && b<=0) || p>6n*q || (q%2n===0n && q>BigInt(next+2))) return m;
    if(BigInt(b)*q===BigInt(m)*p) {
      // The replayed small origin fractions terminate early. Assert exact conversion.
      b=Number(p); insist(Number.isSafeInteger(b),'large reset numerator'); p=0n; q=1n;
    } else {
      const g=gcd(b,m);
      if(g===1) { b+=m+R; p+=q; }
      else { b/=g; const h=bgcd(p,BigInt(g)); p/=h; q*=BigInt(g)/h; }
    }
  }
  throw Error('unresolved replay');
}
function verify(first,last) {
  const stats={offsets:0,seeds:0,smallReplays:0,lastReplay:0,lastEndpoint:0};
  for(let R=first;R<=last;R+=2) {
    insist(R>=5 && R%2===1,'odd offset required');
    stats.offsets++;
    for(const seed of R<12 ? [-1,1,R-1,R+1] : [1]) {
      stats.seeds++;
      const rows=walk(R,seed);
      for(let j=0;j<rows.length;j++) {
        const [N,d,U]=rows[j];
        const upper = j+1 < rows.length ? BigInt(rows[j+1][0]-1) : Q;
        if(certificate(d,U,upper)) {
          stats.lastEndpoint=Math.max(stats.lastEndpoint,N); continue;
        }
        insist(upper<100000n,'last certificate missing');
        for(let q=BigInt(N);q<=upper;q++) {
          if(q%2n===0n && q>4n) continue; // At m=1 the even-denominator escape applies.
          const lo=R<12 ? 0n:1n, hi=R<12 ? 6n*q:(q-1n)/BigInt(R-7);
          const r=((-q*U-lo)%d+d)%d;
          for(let p=lo+r;p<=hi;p+=d) if(bgcd(p,q)===1n) {
            stats.smallReplays++;
            stats.lastReplay=Math.max(stats.lastReplay,replay(R,seed,p,q));
          }
        }
      }
    }
  }
  return stats;
}
function checkWindows() {
  const examples=[[4,43],[5,103],[6,53],[7,61],[8,71],[9,97],[10,89],[11,1571],[12,107]];
  let cases=0;
  for(const [R,p] of examples) {
    for(let d=2;d*d<=p;d++) insist(p%d!==0,'nonprime test index');
    const odd=R%2===1, h=odd ? 2*p : p, start=h-(odd?8:9);
    insist(h>=8*R && (odd ? (p+2)%(R*(R+2))===0 : (p+1)%R===0),'bad progression');
    for(let initial=1;initial<=16*h;initial++) {
      let b=initial, hit=false, within=true;
      for(let j=0;j<=12;j++) {
        const m=start+j;
        if(m===h-8 && b>16*h) within=false;
        const g=gcd(b,m);
        if(g%2===0) hit=true;
        b=g===1 ? b+m+R : b/g;
      }
      if(within) { insist(hit,'prime-window failure'); cases++; }
    }
  }
  return cases;
}
const first=Number(process.argv[2] || 5), last=Number(process.argv[3] || 999);
insist(Number.isInteger(first) && Number.isInteger(last) && first%2===1 && last%2===1 &&
       5<=first && first<=last && last<=999,'choose odd endpoints between 5 and 999');
console.log(JSON.stringify({windowCases:checkWindows(), ...verify(first,last)}));
