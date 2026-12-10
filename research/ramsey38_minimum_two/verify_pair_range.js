// Exact check for the minimum-support-two branch at incidence totals 48 and 49.

// Run with Node 18 or later. Optional command-line arguments select pair counts (14 through 18).

// No data downloads or packages are needed.

function pairShapes(pairCount) {
  const colors = [0,1,2,3,4,5,6]
  const pop=new Uint8Array(128)
  for(let i=1;i<128;i++) pop[i]=1+pop[i&(i-1)]
  const edges=[],index=new Map()
  for(let j=1;j<7;j++) for(let i=0;i<j;i++) { const p=(1<<i)|(1<<j);index.set(p,edges.length);edges.push(p) }
  const perms=[]
  function permute(done,free) {
    if(free.length) {for(const c of free) permute([...done,c],free.filter(n=>n!==c));return}
    const masks=Uint8Array.from({length:128},(_,m)=>colors.reduce((v,c)=>v|((m>>c&1)<<done[c]),0))
    const edgeBits=edges.map(p=>1<<index.get(masks[p]))
    const lut=new Int32Array(384)
    for(let j=0;j<3;j++) for(let m=1;m<128;m++) lut[j*128+m]=lut[j*128+(m&(m-1))]|edgeBits[7*j+31-Math.clz32(m&-m)]
    perms.push({masks,lut})
  }
  permute([],colors)
  const image=(f,m)=>f.lut[m&127]|f.lut[128+((m>>7)&127)]|f.lut[256+(m>>14)]
  const shapes=[],universe=1<<21,seen=new Uint8Array(universe),layerCounts={}
  for(let doubled=0;doubled<=3;doubled++) {
    const holes=21-pairCount+doubled
    let graphs=0,labeled=0
    for(let mask=(1<<holes)-1;mask<universe;) {
      const holeMask=mask
      const bit=mask&-mask, next=mask+bit
      mask=next|(((next^mask)>>>2)/bit)
      labeled++
      if(seen[holeMask])continue
      graphs++
      const aut=[]
      for(const perm of perms) {const im=image(perm,holeMask);seen[im]=1;if(im===holeMask)aut.push(perm)}
      const marks=new Set()
      function mark(start,left,occupied,marked) {
        if(left) {
          for(let i=start;i<21;i++)if(!(holeMask>>i&1)&&!(edges[i]&occupied))mark(i+1,left-1,occupied|edges[i],marked|(1<<i))
          return
        }
        if(marks.has(marked))return
        const group=[]
        for(const f of aut){const im=image(f,marked);marks.add(im);if(im===marked)group.push(f.masks)}
        const mult=new Uint8Array(128),rows=[],degrees=new Uint8Array(7)
        for(let i=0;i<21;i++)if(!(holeMask>>i&1)){
          const p=edges[i]; mult[p]=1+(marked>>i&1)
          for(let j=0;j<mult[p];j++)rows.push(p)
          for(const c of colors) if(p>>c&1)degrees[c]+=mult[p]
        }
        if(degrees.some(v=>v>7))return
        const cap=new Int8Array(128),base=new Int8Array(128)
        for(let u=0;u<128;u++) if(pop[u]===3||pop[u]===4){
          let inner=0,matching=0
          for(const p of edges)if((p&u)===p){
            inner+=mult[p]
            if(p<(p^u))matching+=Math.min(mult[p],mult[p^u])
          }
          cap[u]=pop[u]+(pop[u]===4?matching:0)-inner
          if(cap[u]<0)return
          base[u]=inner-4
        }
        shapes.push({holeMask,marked,rows,group,degrees,cap,base})
      }
      mark(0,doubled,0,0)
    }
    layerCounts[holes]={unlabeled:graphs,labeled}
  }
  return {shapes,layerCounts,pop}
}

function largerCompletions(pairCount,base,consume,begin=0,end=base.shapes.length) {
  const {shapes,pop}=base,n=21-pairCount
  const fits=Array.from({length:128},(_,v)=>Array.from({length:128},(_,i)=>i).filter(u=>(pop[u]===3||pop[u]===4)&&(u&v)===v))
  const choices=Array.from({length:n+1},(_,k)=>Array.from({length:1<<n},(_,i)=>i).filter(m=>pop[m]===k))
  const counts=[]
  for(let si=begin;si<end;si++) {
    const shape=shapes[si], classes=new Set(), degrees=shape.degrees
    let raw=0,valid=0,baseDemand=0
    for(let u=0;u<128;u++)if(pop[u]===4)baseDemand+=Math.max(0,shape.base[u])
    const rows=new Uint8Array(n), used=new Uint8Array(128)
    for(let weak=0;weak<=7;weak++) {
      const surplus=49-Number(weak<7)-2*pairCount-3*n
      if(surplus<0)continue
      const limit=Math.min(5,3+surplus)
      const colOptions=Array.from(degrees,(d,c)=>choices[7-d-(c===weak?1:0)]||[])
      function visit(c) {
        if(c>=0){
          const b=1<<c
          let equal=0
          for(let i=1;i<n;i++)if(rows[i]===rows[i-1])equal|=1<<i
          for(const option of colOptions[c]){
            if(equal & ~option & (option<<1))continue
            let impossible=false,excess=0
            for(let i=0;i<n;i++) {
              if(option>>i&1)rows[i]|=b
              const v=pop[rows[i]]
              if(v>limit||v+c<3)impossible=true
              excess+=Math.max(0,v-3)
            }
            if(!impossible && excess<=surplus)visit(c-1)
            for(let i=0;i<n;i++)if(option>>i&1)rows[i]^=b
          }
          return
        }
        raw++
        let demand=baseDemand,ok=true
        for(const r of rows)for(const u of fits[r]){
          if(++used[u]>shape.cap[u])ok=false
          if(pop[u]===4&&used[u]+shape.base[u]>0)demand++
        }
        for(const r of rows)for(const u of fits[r])used[u]--
        if(!ok||2*demand>5*pairCount)return
        valid++
        let best=Infinity,bestRows
        for(const f of shape.group){
          const v=Array.from(rows,r=>f[r]).sort((a,b)=>a-b)
          const key=v.reduce((k,r)=>k*128+r,0)
          if(key<best){best=key;bestRows=v}
        }
        if(!classes.has(best)){classes.add(best);consume([...bestRows,...shape.rows])}
      }
      visit(6)
    }
    counts.push({shape:si,holes:shape.holeMask,marks:shape.marked,raw,valid,orbits:classes.size})
  }
  return counts
}

function graphCertificate(rows) {
  const population = n => {
    n -= (n >>> 1) & 0x55555555
    n = (n & 0x33333333) + ((n >>> 2) & 0x33333333)
    return (((n + (n >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24
  }
  const first = n => 31 - Math.clz32(n & -n)
  const created = new Uint32Array(21)
  const open = new Uint32Array(21)
  for (let i = 0; i < 21; i++) for (let j = 0; j < 21; j++) {
    if (!(rows[i] & rows[j])) open[i] |= 1 << j
  }
  const certificate = []
  function visit(present, undecided) {
    let best = 29
    let witness = 0
    function search(pool, chosen, size, colors, cost, ceiling) {
      if (cost > ceiling || cost >= best) return
      if (size > population(colors)) { witness = chosen; best = cost; return }
      if (size >= 8) return
      while (pool && size+population(pool) > population(colors) && cost < best) {
        const i = first(pool)
        const bit = 1 << i
        pool ^= bit
        const expense = cost + population(undecided[i] & chosen)
        if (expense > ceiling || expense >= best) continue
        let rest = pool & ~present[i]
        if (expense === ceiling || expense+1 === best)
          for (let t = chosen | bit; t; t &= t-1) rest &= ~undecided[first(t)]
        search(rest, chosen | bit, size+1, colors | rows[i], expense, ceiling)
      }
    }
    for (const cap of [0, 1, 2, 4, 8, 28]) {
      search((1 << 21)-1, 0, 0, 0, 0, cap)
      if (witness) break
    }
    if (!witness) throw Error("A compatible graph survived")
    certificate.push(witness)
    for (let t = witness; t; t &= t-1) {
      const a = first(t)
      for (let v = (t & (t-1)) & undecided[a]; v; v &= v-1) {
        const b = first(v)
        const next = present.slice()
        const left = undecided.slice()
        next[a] |= 1 << b
        next[b] |= 1 << a
        left[a] &= ~(1 << b)
        left[b] &= ~(1 << a)
        for (let s = next[a] & left[b]; s; s &= s-1) {
          const j = first(s); left[j] &= ~(1 << b); left[b] &= ~(1 << j)
        }
        for (let s = next[b] & left[a]; s; s &= s-1) {
          const j = first(s); left[j] &= ~(1 << a); left[a] &= ~(1 << j)
        }
        visit(next, left)
        undecided[a] &= ~(1 << b)
        undecided[b] &= ~(1 << a)
      }
    }
  }
  visit(created, open)
  return certificate
}

function replay(rows, certificate) {
  let position = 0
  function visit(edges, rejected) {
    const mask = certificate[position++]
    if (!Number.isInteger(mask) || mask <= 0 || mask >= 1 << 21) throw Error("Invalid node")
    const selected = rows.map((_, i) => i).filter(i => mask & (1 << i))
    const union = selected.reduce((n, i) => n | rows[i], 0)
    if (selected.length <= union.toString(2).replace(/0/g, '').length) throw Error("Witness is too small")
    for (const a of selected) for (const b of selected) if (a < b) {
      const id = a*21+b
      if (edges.has(id)) throw Error("Witness already contains an edge")
      if (rows[a] & rows[b] || rejected.has(id)) continue
      let triangle = false
      for (let i = 0; i < 21; i++) {
        if (edges.has(Math.min(i,a)*21+Math.max(i,a)) &&
            edges.has(Math.min(i,b)*21+Math.max(i,b))) { triangle = true; break }
      }
      if (triangle) continue
      visit(new Set([...edges, id]), new Set(rejected))
      rejected.add(id)
    }
  }
  visit(new Set(), new Set())
  if (position !== certificate.length) throw Error("Unused certificate nodes")
}



function verifyPairRange(pairCounts, log) {
  const result=[]
  for(const p of pairCounts){
    if(!Number.isInteger(p)||p<14||p>18)throw Error("Pick a pair count from 14 through 18")
    const atlas=pairShapes(p)
    let nodes=0,largest=0
    const profileResults={}
    const shapes=largerCompletions(p,atlas,rows=>{
      const tree=graphCertificate(rows)
      replay(rows,tree)
      nodes+=tree.length
      largest=Math.max(largest,tree.length)
      const profile=rows.slice(0,21-p).map(x=>atlas.pop[x]).sort().join("")
      const record=profileResults[profile]||(profileResults[profile]={cases:0,nodes:0})
      record.cases++;record.nodes+=tree.length
    })
    const summary={p,shapes:atlas.shapes.length,raw:0,numericallyPossible:0,orbits:0,nodes,largest,profileResults}
    for(const x of shapes) {summary.raw+=x.raw;summary.numericallyPossible+=x.valid;summary.orbits+=x.orbits}
    result.push(summary);log(summary)
  }
  return result
}
const expected = {"14":[186,948,2488],"15":[79,5768,19276],"16":[30,7967,37461],"17":[13,2608,22342],"18":[5,210,16766]}
const requested = process.argv.length>2 ? process.argv.slice(2).map(Number) : [14,15,16,17,18]
const results = verifyPairRange(requested, summary => {
  const want=expected[summary.p]
  if(summary.shapes!==want[0]||summary.orbits!==want[1]||summary.nodes!==want[2])throw Error("Certificate totals changed")
  console.log(JSON.stringify(summary))
})
console.log("Verified",results.reduce((s,v)=>s+v.orbits,0),"support representatives and",results.reduce((s,v)=>s+v.nodes,0),"certificate nodes.")
