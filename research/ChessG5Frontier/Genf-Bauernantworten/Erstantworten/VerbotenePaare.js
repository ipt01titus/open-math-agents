// SPDX-License-Identifier: Apache-2.0
// Exact number of normalized first-reply functions T for which
// T(T(S_i))=D_i for some i. First m labels S, then m labels D.
"use strict";
function forbiddenCounts() {
  function fact(k) {
    if (k < 0) throw Error("negative argument");
    let a=1n;
    for(let i=1; i<=k; ++i)a*=BigInt(i);
    return a;
  }
  const falling=(n,j)=>fact(n)/fact(n-j);
  const choose=(n,j)=>falling(n,j)/fact(j);
  function intersection(n,k) {
    let count=0n;
    for(let r=0;r<=Math.floor(k/2);++r) {
      const arrows=falling(k,2*r)/fact(r);
      const other=falling(n-k-r,k-2*r);
      count+=arrows*other*BigInt(n)**BigInt(n-2*k+r);
    }
    return count;
  }
  function histogram(n,m) {
    const h=Array(m+1).fill(0n);
    for(let j=m;j>=0;--j){
      h[j]=choose(m,j)*intersection(n,j);
      for(let k=j+1;k<=m;k++)h[j]-=choose(k,j)*h[k];
      if(h[j]<0n)throw Error("negative count");
    }
    if(h.reduce((a,b)=>a+b)!==BigInt(n)**BigInt(n))throw Error("wrong total");
    return h;
  }
  function brute(n,m){
    const t=Array(n).fill(0),h=Array(m+1).fill(0n);
    function rec(i) {
      if(i<n) {for(let j=0;j<n;++j){t[i]=j;rec(i+1);}return;}
      let a=0;
      for(let j=0;j<m;j++)if(t[t[j]]===m+j)a++;
      h[a]++;
    }
    rec(0);return h;
  }
  for(let n=2;n<=7;n++)for(let m=1;2*m<=n;m++) {
    if(String(brute(n,m))!==String(histogram(n,m)))throw Error("test failed");
  }
  const h=histogram(20,8);
  const total=20n**20n, excluded=total-h[0];
  return [
    "Small counts by exhaustive enumeration for n=2 through 7 agree.",
    "Tables by number of forbidden pairs present (0 to 8): "+h.join(", "),
    "Excluded directly: "+excluded+" of "+total,
    "Percentage rounded: "+(100*Number(excluded)/Number(total)).toFixed(6)+"%"
  ].join("\n");
}
console.log(forbiddenCounts());
