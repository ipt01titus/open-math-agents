// SPDX-License-Identifier: Apache-2.0
// Run with node ReplyBounds.js. No dependencies.
// Rows and columns are indexed by a White move, with Black reflected to rank 1.
// The abstract model only assumes the 160 full-game pawn inequalities.
"use strict";
function census() {
  const all = n => Array.from({length:n}, (_,i) => i);
  const S = all(8), K = all(4).map(i=>i+8), D = all(8).map(i=>i+12);
  const moves = [...S,...K,...D], third = [...S,...K];
  const names = [..."abcdefgh"].map(x=>x+"3").concat(["Na3","Nc3","Nf3","Nh3"],
    [..."abcdefgh"].map(x=>x+"4"));
  function check(p) { if(!p) throw Error("check failed"); }
  const cell = (u,v) => 20*u+v;
  const constraints = S.flatMap(i=>moves.map(u=>[cell(i,u),cell(u,D[i])]));
  const triples = S.flatMap(i=>S.map(j=>[cell(i,j),cell(j,D[i]),cell(D[i],D[j])]));
  const pairs = S.flatMap(i=>K.map(k=>[cell(i,k),cell(k,D[i])]));
  const free = [...D,...K].flatMap(u=>third.map(v=>cell(u,v)));
  const components = [...triples,...pairs,...free.map(p=>[p])];
  check(components.flat().length===400 && new Set(components.flat()).size===400);
  const key = (a,b)=>Math.min(a,b)+"-"+Math.max(a,b);
  const edgeSet = new Set(constraints.map(([a,b])=>key(a,b)));
  check(edgeSet.size===160);
  for(const part of components) for(let i=1;i<part.length;i++)
    check(edgeSet.delete(key(part[i-1],part[i])));
  check(!edgeSet.size);

  // Outcomes in White's order: 0 loss, 1 draw, 2 win.
  // Independent local minimum check for every assignment of safe-vertex requirements.
  for(const size of [1,2,3]) for(const mask of all(1<<size)) {
    let min = Infinity;
    for(const code of all(3**size)) {
      const v=all(size).map(i=>Math.floor(code/3**i)%3);
      if(v.some((x,i)=>((mask>>i)&1) && !x)) continue;
      if(v.some((x,i)=>i && x+v[i-1]<2)) continue;
      min=Math.min(min,v.filter(x=>x>0).length);
    }
    const expected = size===1 ? mask : size===2 ? 1+Number(mask===3) :
      1+Number((mask&5)!==0)+Number(mask===7);
    check(min===expected);
  }

  // Every abstract row profile can attain the lower bound. A row's
  // required value is the minimum of its twenty White outcomes.
  function realise(profile) {
    const a=Array(400).fill(0), wanted=p=>profile[Math.floor(p/20)]!==0;
    for(const [l,m,r] of triples) {
      if(wanted(l) && wanted(r) && !wanted(m)) {a[l]=2; a[r]=2;}
      else {a[m]=2; if(wanted(l))a[l]=2; if(wanted(r))a[r]=2;}
    }
    for(const [l,r] of pairs) {
      if(wanted(l)) a[l]=2;
      if(!wanted(l) || wanted(r)) a[r]=2;
    }
    for(const p of free) if(wanted(p))a[p]=2;
    // For a drawn row set one entry to 1. A chosen S_i,S_i is
    // adjacent only to S_i,D_i in that same safe row.
    for(const u of moves) if(profile[u]===1) a[cell(u,S.includes(u)?u:K[0])]=1;
    for(const [l,r] of constraints)check(a[l]+a[r]>=2);
    const row = u=>a.slice(u*20,u*20+20);
    for(const u of moves)check(Math.min(...row(u))===profile[u]);
    const s=S.filter(i=>profile[i]).length, d=D.filter(i=>profile[i]).length;
    const k=K.filter(i=>profile[i]).length, b=S.filter(i=>profile[i]&&profile[D[i]]).length;
    const predicted=96+8*(s+d-b)+12*(d+k)+s*(b+k);
    const count=a.filter(x=>x!==0).length;
    check(predicted===count);
    const n=moves.map(u=>row(u).filter(x=>x===0).length);
    check(n.slice(0,12).reduce((x,y)=>x+y,0)<=144);
    const books=n.reduce((x,y)=>x*BigInt(y),1n);
    return {count,books,root:Math.max(...profile)};
  }
  const minimum=Array(21).fill(Infinity);
  let profiles=0, checked=0, extreme=0n, singleton=[];
  const choose=(n,k)=>k<0||k>n?0:k===0?1:choose(n-1,k-1)+choose(n-1,k);
  let represented=0;
  for(const s of all(9))for(const d of all(9))for(const b of all(9))for(const k of all(5)) {
    if(b>Math.min(s,d) || s+d-b>8)continue;
    const safe=[...S.slice(0,s),...D.slice(0,b),...D.slice(s,s+d-b),...K.slice(0,k)];
    const n=s+d+k;
    const multiplicity=choose(8,s)*choose(s,b)*choose(8-s,d-b)*choose(4,k);
    represented+=multiplicity*2**n;
    profiles++;
    for(const v of [1,2]) {
      const t=realise(moves.map(u=>safe.includes(u)?v:0));
      minimum[n]=Math.min(minimum[n],t.count);
      if(t.books>extreme)extreme=t.books;
      checked++;
    }
  }
  check(represented===3**20);
  for(const u of moves)for(const v of [1,2]) {
    const t=realise(moves.map(j=>j===u?v:0));
    check(t.count===(S.includes(u)?104:K.includes(u)?108:116));
    singleton.push([names[u],v,t.count]);
  }
  // Integer check of the arithmetic inequality used to bound the product.
  for(let x=0n;x<=20n;x++)check(x*13n**12n*12n**x<=12n**13n*13n**x);
  const cap=12n**12n * 20n**8n, total=20n**20n;
  check(extreme===cap && cap*244140625n===total*531441n);
  return [
    "Pair constraints: "+constraints.length,
    "Components: "+triples.length+" paths on three vertices, "+pairs.length+" edges, "+free.length+" isolated vertices",
    "Parameter combinations (s,d,b,k): "+profiles,
    "Canonical uniform draw/win tests: "+checked,
    "Single safe row scenarios: "+singleton.length,
    "Row profiles represented by the construction (not enumerated individually): "+represented,
    "Minima by number of nonlosing first moves (0 to 20): "+minimum.join(", "),
    "Maximum winning first-reply tables allowed by pair constraints: "+cap,
    "All first-reply tables: "+total,
    "Exact ratio: 531441/244140625 = 0.2176782336%"
  ].join("\n");
}
console.log(census());
