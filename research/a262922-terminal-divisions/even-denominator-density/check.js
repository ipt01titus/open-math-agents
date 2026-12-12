"use strict";
// Integer regression checks for the local arithmetic. Run with Node.js.
// No packages, network, randomness, or Lean evaluation are needed.
function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}
function assert(ok) {
  if (!ok) throw new Error("failed check");
}
function step(R,m,x) {
  const g=gcd(m,x);
  return g===1?x+m+R:x/g;
}
function rough(m,B) {
  for (let d=3;d<=B;d+=2) if (m%d===0) return false;
  return true;
}
function run() {
  let evenR=0, oddR=0, growth=0, cancel=0, repeated=0;
  for(let R=4;R<=19;R++) for(let m=2;m<=202;m+=2)
    for(let x=1;x<=241;x++) {
      const y=step(R,m,x), z=step(R,m+1,y);
      const g=gcd(m,x), h=gcd(m+1,y);
      const B=Math.max(g,h);
      if(rough(R%2?m:m+1,B)) {
        assert(g%2===0 || gcd(m+2,z)%2===0);
        if(R%2) oddR++; else evenR++;
      }
    }
  for(let R=4;R<=9;R++) for(let q=1;q<=16;q++)
    for(let n=1;n<6*q;n++) if(gcd(n,q)===1)
      for(let m=2;m<79;m++) {
        const a=(m+R-1)*n;
        for(let x=Math.max(1,Math.floor(a/q)-35);x<=Math.floor(a/q)+1;x++) {
          const g=gcd(m,x), b=a+q-q*x;
          if(q%2===0 && g%2===0) {
            assert((q*g/gcd(g,n))%(2*q)===0);
            growth++;
          }
          if(n%g!==0) continue;
          assert(g===gcd(m,gcd(n,Math.abs(b-q))));
          const nn=g===1?n+q:n/g;
          const bb=(m+R)*nn+q-q*step(R,m,x);
          assert(g*bb+q===b+n+g*q);
          cancel++;
        }
      }
  // For a small modulus P, compare the complete histogram at each parity
  // with the reduced residue counts after the change of variables.
  for(const P of [3,15,105,1155]) for(const parity of [0,1])
    for(const len of [1,2,7,20,43]) {
      const freq=Array(len+1).fill(0);
      for(let i=0;i<P;i++) {
        let a=0,b=0;
        for(let k=0;k<len;k++) {
          if(gcd(2*i+parity+2*k,P)===1) a++;
          if(gcd(i+k,P)===1) b++;
        }
        freq[a]++; freq[b]--;
        repeated++;
      }
      assert(freq.every(x=>x===0));
    }
  return {evenR,oddR,growth,cancel,residueStarts:repeated};
}
console.log(JSON.stringify(run()));
