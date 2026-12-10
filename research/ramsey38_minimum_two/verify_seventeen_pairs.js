// Run with node verify_seventeen_pairs.js. No packages or input files are required.
// The tree search and its independent replay are shared with the eighteen-pair verifier.

function seventeenCensus() {
  const colors = [0,1,2,3,4,5,6]
  const pop = Array.from({length:128}, (_, m) => m.toString(2).replace(/0/g, '').length)
  const pairs = [], label = new Map()
  for (let j=1; j<7; j++) for (let i=0; i<j; i++) {
    const pair = (1<<i)|(1<<j); label.set(pair, pairs.length); pairs.push(pair)
  }
  const permutations = []
  function permute(assigned, free) {
    if (!free.length) {
      const masks = Array.from({length:128}, (_, m) => colors.reduce((v,c) => v | ((m>>c & 1)<<assigned[c]), 0))
      permutations.push({masks, edgeBits:pairs.map(p=>1<<label.get(masks[p]))})
      return
    }
    for (const c of free) permute([...assigned,c],free.filter(x=>x!==c))
  }
  permute([],colors)
  const shapes = []
  for (let k=0; k<=2; k++) {
    const rows=[3,3]
    for (let c=2; c<7; c++) {
      rows.push((1<<c)|(c<2+k ? 1 : 2))
      for (let d=2; d<c; d++) rows.push((1<<c)|(1<<d))
    }
    shapes.push({name:"double-"+k,pairs:rows.sort((a,b)=>a-b)})
  }
  const seen = new Set()
  for(let a=0;a<21;a++) for(let b=0;b<a;b++) for(let c=0;c<b;c++) for(let d=0;d<c;d++) {
    const holes=[a,b,c,d].reduce((m,i)=>m|(1<<i),0)
    if(seen.has(holes)) continue
    for(const perm of permutations) {
      const t=perm.edgeBits; seen.add(t[a]|t[b]|t[c]|t[d])
    }
    shapes.push({name:"holes-"+holes,pairs:pairs.filter((_,i)=>!(holes>>i&1)).sort((x,y)=>x-y)})
  }
  if(seen.size!==5985 || shapes.length!==13) throw Error("Four-hole classification failed")
  const available = Array.from({length:5}, (_, k)=>Array.from({length:16},(_,m)=>m).filter(m=>pop[m]===k))
  const representatives=[], counts=[]
  for(const shape of shapes) {
    const mult=new Uint8Array(128)
    for(const p of shape.pairs) mult[p]++
    const automorphisms=permutations.filter(f=>pairs.every(p=>mult[p]===mult[f.masks[p]])).map(f=>f.masks)
    const degrees=colors.map(c=>shape.pairs.filter(p=>p>>c&1).length)
    const capacity=[], quartets=[]
    for(let u=0;u<128;u++) if(pop[u]===3 || pop[u]===4) {
      const inner=pairs.filter(p=>(p&u)===p)
      const total=inner.reduce((s,p)=>s+mult[p],0)
      const complementary=inner.reduce((s,p)=>s+(p<(p^u)?Math.min(mult[p],mult[p^u]):0),0)
      capacity.push([u,pop[u]+(pop[u]===4?complementary:0)-total])
      if(pop[u]===4) quartets.push([u,total-4])
    }
    const classes=new Map()
    let raw=0, valid=0
    for(let weak=0;weak<8;weak++) {
      const options=degrees.map((d,c)=>available[7-d-(c===weak?1:0)]||[])
      function visit(c,a,b,d,e) {
        if(c<7) {
          for(const choice of options[c]) visit(c+1,a|((choice&1)<<c),b|((choice>>1&1)<<c),d|((choice>>2&1)<<c),e|((choice>>3&1)<<c))
          return
        }
        if(a>b || b>d || d>e || Math.min(pop[a],pop[b],pop[d],pop[e])<3 || Math.max(pop[a],pop[b],pop[d],pop[e])>5) return
        raw++
        function inside(u) { return Number((a&u)===a)+Number((b&u)===b)+Number((d&u)===d)+Number((e&u)===e) }
        for(const [u,cap] of capacity) if(inside(u)>cap) return
        let demand=0
        for(const [u,base] of quartets) demand+=Math.max(0,base+inside(u))
        if(2*demand>5*17) return
        valid++
        let best=Infinity, tuple
        for(const f of automorphisms) {
          const q=[f[a],f[b],f[d],f[e]].sort((x,y)=>x-y)
          const code=((q[0]*128+q[1])*128+q[2])*128+q[3]
          if(code<best){best=code;tuple=q}
        }
        if(!classes.has(best)) classes.set(best,[...tuple,...shape.pairs])
      }
      visit(0,0,0,0,0)
    }
    counts.push({shape:shape.name,raw,valid,orbits:classes.size})
    representatives.push(...classes.values())
  }
  return {counts,representatives}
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


const census = seventeenCensus()
let nodes = 0
const profiles = new Map()
for (const rows of census.representatives) {
  const certificate = graphCertificate(rows)
  replay(rows, certificate)
  nodes += certificate.length
  const profile = rows.slice(0,4).map(x=>x.toString(2).replace(/0/g, '').length).sort().join('')
  profiles.set(profile, (profiles.get(profile) || 0) + 1)
}
if (census.representatives.length !== 2608 || nodes !== 22342)
  throw Error("Unexpected final certificate totals")
console.log(census.counts)
console.log(Object.fromEntries(profiles))
console.log(`Verified ${census.representatives.length} representatives and ${nodes} certificate nodes.`)
