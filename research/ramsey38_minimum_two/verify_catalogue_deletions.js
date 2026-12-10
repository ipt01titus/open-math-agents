// Verify 21- and 20-vertex seeds obtained by deleting vertices from the 191 catalogue graphs.
// Usage: node verify_catalogue_deletions.js r37_22.g6 [six|seven|both]
//
// References and the extension argument are in PairRangeAndDegreeFive.md.
"use strict"
const fs = require("node:fs")
const crypto = require("node:crypto")

function checkDegreeSixDeletions(lines, first=0, last=lines.length) {
  const bitIndex = mask => 31-Math.clz32(mask&-mask)
  const size = mask => {let n=0; for(;mask;mask&=mask-1)n++; return n}
  const degree=6, order=21, all=(1<<order)-1
  const totals={parents:0,deletions:0,fullFamilies:0,repeatEligible:0,searchNodes:0}
  function check(adj) {
    const stable=Array.from({length:7},()=>[]), maxima=[]
    function subsets(pool,mask,covered,k) {
      if(k>6)throw Error("Independent seven in seed")
      stable[k].push(mask)
      if(k>=5 && (mask|covered)===all)maxima.push(mask)
      while(pool) {
        const i=bitIndex(pool);pool&=pool-1
        subsets(pool&~adj[i],mask|(1<<i),covered|adj[i],k+1)
      }
    }
    subsets(all,0,0,0)
    const missed=maxima.map(m=>stable[6].reduce((v,s,j)=> !(s&m)?v|(1n<<BigInt(j)):v,0n))
    if(missed.includes(0n))totals.repeatEligible++
    const compatible=missed.map(x=>missed.map(y=>!(x&y)))
    // Pairwise compatibility permits repetition precisely when the two identical choices hit all six-sets.
    const cache=new Map([[0,0]])
    function alpha(mask) {
      let v=cache.get(mask)
      if(v!==undefined)return v
      const i=bitIndex(mask),rest=mask&(mask-1)
      v=Math.max(alpha(rest),1+alpha(rest&~adj[i]))
      cache.set(mask,v);return v
    }
    const limit=1<<degree
    const count=Uint8Array.from({length:limit},(_,i)=>size(i))
    const remaining=Array.from({length:degree+1},()=>new Int32Array(limit))
    remaining[0][0]=all
    function visit(candidates,k) {
      totals.searchNodes++
      if(k===degree) {
        totals.fullFamilies++
        throw Error("Compatible full extension of a seed deletion")
      }
      const length=1<<k,prev=remaining[k],out=remaining[k+1]
      out.set(prev.subarray(0,length),0)
      for(let p=0;p<candidates.length;p++) {
        const i=candidates[p], uncovered=all^maxima[i]
        let possible=true
        for(let m=length-1;m>=0;m--){
          const next=prev[m]&uncovered;out[length+m]=next
          if(count[m]>=2 && alpha(next)>=7-count[m]){possible=false;break}
        }
        if(!possible)continue
        const next=[]
        for(let j=p;j<candidates.length;j++)if(compatible[i][candidates[j]])next.push(candidates[j])
        visit(next,k+1)
      }
    }
    visit(maxima.map((_,i)=>i),0)
  }
  for(let parent=first;parent<last;parent++){
    const line=lines[parent]
    if(line.length!==40||line[0]!=="U")throw Error("Unexpected parent graph")
    const adj=new Int32Array(22)
    for(let j=1;j<22;j++)for(let i=0;i<j;i++){
      const bit=j*(j-1)/2+i
      if((line.charCodeAt(1+Math.floor(bit/6))-63)>>(5-bit%6)&1){adj[j]|=1<<i;adj[i]|=1<<j}
    }
    for(let omit=0;omit<22;omit++){
      const low=(1<<omit)-1
      const reduced=Array.from(adj).filter((_,i)=>i!==omit).map(m=>(m&low)|((m>>(omit+1))<<omit))
      check(reduced);totals.deletions++
    }
    totals.parents++
  }
  return totals
}

function doubleDeletions(lines) {
  const bitIndex = n => 31-Math.clz32(n&-n)
  const size = n=>{let s=0;for(;n;n&=n-1)s++;return s}
  let tested=0
  const byEdges={}, qualifying=[]
  for(let p=0;p<lines.length;p++){
    const line=lines[p],adj=new Int32Array(22)
    for(let j=1;j<22;j++)for(let i=0;i<j;i++){
      const b=j*(j-1)/2+i
      if((line.charCodeAt(1+Math.floor(b/6))-63)>>(5-b%6)&1){adj[j]|=1<<i;adj[i]|=1<<j}
    }
    const degrees=Array.from(adj,size),e=degrees.reduce((a,b)=>a+b,0)/2
    for(let x=0;x<22;x++)for(let y=x+1;y<22;y++){
      tested++
      const left=e-degrees[x]-degrees[y]+Number(Boolean(adj[x]&(1<<y)))
      byEdges[left]=(byEdges[left]||0)+1
      if(left===49){
        const verts=Array.from({length:22},(_,i)=>i).filter(i=>i!==x&&i!==y)
        const rows=verts.map(i=>verts.reduce((a,j,k)=>a|((adj[i]>>j&1)<<k),0))
        qualifying.push(rows)
      }
    }
  }
  return {tested,byEdges,qualifying}
}

function regularSeed(adj) {
  const n=20,all=(1<<n)-1
  const idx=m=>31-Math.clz32(m&-m)
  const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n}
  const stable=Array.from({length:7},()=>[])
  function sets(pool,mask,k){
    if(k>6)throw Error("Independent seven in seed")
    stable[k].push(mask)
    while(pool){const i=idx(pool);pool&=pool-1;sets(pool&~adj[i],mask|(1<<i),k+1)}
  }
  sets(all,0,0)
  const traces=stable[6]
  const misses=traces.map(m=>traces.reduce((a,t,k)=>a|((t&m)?0n:1n<<BigInt(k)),0n))
  const compatible=misses.map(x=>misses.map(y=>!(x&y)))
  const remaining=Uint8Array.from(adj,row=>7-pop(row))
  if(remaining.reduce((a,b)=>a+b,0)!==42)throw Error("Seed has wrong edge count")
  let nodes=0,degreeFamilies=0,fullFamilies=0
  const chosen=[]
  function visit(candidates,picks) {
    nodes++
    if(picks===0) {
      if(remaining.some(Boolean))throw Error("Invalid exact cover")
      degreeFamilies++
      for(let sub=1;sub<128;sub++){
        const k=pop(sub)
        if(k<3)continue
        let union=0
        for(let t=sub;t;t&=t-1)union|=traces[chosen[idx(t)]]
        if(stable[8-k].some(s=>!(s&union)))return
      }
      fullFamilies++
      throw Error("Possible regular extension")
    }
    let must=0,full=0
    for(let i=0;i<n;i++){
      if(remaining[i]===0)full|=1<<i
      if(remaining[i]===picks)must|=1<<i
    }
    for(let p=0;p<candidates.length;p++){
      const i=candidates[p],m=traces[i]
      if((m&must)!==must||(m&full))continue
      const next=[]
      for(let j=p;j<candidates.length;j++)if(compatible[i][candidates[j]])next.push(candidates[j])
      for(let t=m;t;t&=t-1)remaining[idx(t)]--
      chosen.push(i);visit(next,picks-1);chosen.pop()
      for(let t=m;t;t&=t-1)remaining[idx(t)]++
    }
  }
  visit(traces.map((_,i)=>i),7)
  return {nodes,degreeFamilies,fullFamilies}
}

const lines=fs.readFileSync(process.argv[2],"ascii").split(/\r?\n/).map(s=>s.trim()).filter(Boolean)
const digest=crypto.createHash("sha256").update(lines.join("\n")+"\n","ascii").digest("hex")
if(digest!=="228d886ee01b3003d90c768af57804954f7adccbca901a3eeb3c69ccc020e8c5" || lines.length!==191)
  throw Error("Unexpected graph catalogue")
const mode=process.argv[3]||"both"
if(!["six","seven","both"].includes(mode))throw Error("Expected six, seven or both")
if(mode!=="seven"){
  const result=checkDegreeSixDeletions(lines)
  if(result.deletions!==4202 || result.searchNodes!==57869767 || result.fullFamilies!==0)
    throw Error("Unexpected degree-six result")
  console.log("Minimum degree six:",result)
}
if(mode!=="six"){
  const pairs=doubleDeletions(lines)
  const totals={nodes:0,degreeFamilies:0,fullFamilies:0}
  for(const seed of pairs.qualifying){
    const result=regularSeed(seed)
    for(const key of Object.keys(totals))totals[key]+=result[key]
  }
  if(pairs.tested!==44121 || pairs.qualifying.length!==374 || totals.nodes!==58373698 || totals.degreeFamilies!==0 || totals.fullFamilies!==0)
    throw Error("Unexpected regular result")
  console.log("Minimum degree seven:", {parentAndDeletedPairChoices:pairs.tested, eligibleSeeds:pairs.qualifying.length, ...totals})
}
