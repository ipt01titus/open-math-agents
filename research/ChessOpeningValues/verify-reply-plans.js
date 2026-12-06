// Run with Node.js 18+ using: node verify-reply-plans.js
// All policy counts and products are exact integers.
"use strict";
function check(test, why) { if (!test) throw new Error(why); }
function unique(list) { return new Set(list).size === list.length; }
function product(list) { return list.reduce((p, x) => p * BigInt(x), 1n); }
function falling(n, k) { return product(Array.from({length:k}, (_,i) => n-i)); }
function factorial(n) { return falling(n,n); }
function choose(n,k) { return falling(n,k)/factorial(k); }

// Count policies containing BOTH ends of at least one certified opening pair.
function trapped(n, files) {
  let total = 0n;
  for (let k=1; k<=files; k++) {
    let intersection=0n;
    for (let r=0; r<=Math.floor(k/2); r++) {
      const pairs = falling(k,2*r)/factorial(r);
      const others = falling(n-k-r,k-2*r);
      intersection += pairs*others*BigInt(n)**BigInt(n-2*k+r);
    }
    total += (k%2 === 1 ? 1n : -1n)*choose(files,k)*intersection;
  }
  return total;
}
// Cross-check the formula on complete small universes with disjoint singles and doubles.
function brute(n,files) {
  let hits=0n;
  const policy=Array(n).fill(0);
  for (let p=0; p<n**n; p++) {
    let index=p;
    for (let u=0; u<n; u++) { policy[u]=index%n; index=Math.floor(index/n); }
    for (let f=0; f<files; f++) {
      if (policy[policy[f]]===files+f) { hits++; break; }
    }
  }
  return hits;
}
for (let n=2; n<=7; n++)
  for (let files=1; files<=Math.floor(n/2); files++)
    check(trapped(n,files)===brute(n,files),"inclusion-exclusion, n="+n+", files="+files);

// Use the opening indices in ChessPawnScores.singleIndex.
const n=20, I=Array.from({length:n},(_,i)=>i);
const singles=[0,4,6,8,10,12,16,18], doubles=singles.map(i=>i+1);
const small=I.filter(i=>!doubles.includes(i));
const key=(u,v)=>n*u+v;
const allEdges=[], matching=[];
for (let f=0; f<singles.length; f++) for (const u of I) {
  const edge=[key(u,doubles[f]),key(singles[f],u)];
  allEdges.push(edge);
  if (small.includes(u)) matching.push(edge);
}
check(unique([...singles,...doubles]),"disjoint opening classes");
check(allEdges.length===160 && matching.length===96,"edge counts");
check(unique(matching.flat()) && matching.flat().every(i=>small.includes(Math.floor(i/n))),"disjoint matching in twelve rows");

const sharp=I.flatMap(u=>I.map(v=>small.includes(u)&&doubles.includes(v)?2:0));
function compatible(a) { return allEdges.every(([x,y])=>a[x]+a[y]>=2); }
function blackPlans(a) { return product(I.map(u=>I.filter(v=>a[key(u,v)]===0).length)); }
check(compatible(sharp),"upper-bound witness");
check(compatible(Array(400).fill(1))&&compatible(Array(400).fill(2)),"draw and White-win witnesses");

// A compatible Black-win table with just one winning first-reply plan.
const knight=2;
check(small.includes(knight)&&!singles.includes(knight),"selected knight");
const needle=I.flatMap(u=>I.map(v=>v===knight?0:u===knight&&doubles.includes(v)?2:1));
check(compatible(needle)&&blackPlans(needle)===1n,"unique surviving reply plan");

// Integer product maximization with at most 144 winning cells across twelve rows.
let dp=Array(145).fill(1n);
for(let row=0;row<12;row++) {
  const next=Array(145).fill(0n);
  for(let budget=0;budget<=144;budget++) for(let wins=0;wins<=Math.min(20,budget);wins++) {
    const candidate=BigInt(wins)*dp[budget-wins];
    if(candidate>next[budget]) next[budget]=candidate;
  }
  dp=next;
}
const max=dp[144]*20n**8n, total=20n**20n;
check(dp[144]===12n**12n && blackPlans(sharp)===max,"sharp maximum");
const direct=trapped(20,8);
const result={matching:matching.length,checkedPairs:allEdges.length,total:String(total),
  directlyExcluded:String(direct),maxWinningInOneTable:String(max),
  minFailingInOneTable:String(total-max)};
console.log(JSON.stringify(result,null,2));
