// Run with node verify_eighteen_pairs.js. No packages or input files are required.
// The generator enumerates three holes in K7 and all assignments of three larger rows.
// A separate checker replays each witness using ordinary sets of unordered edges.

function census() {
  const colors = Array.from({length: 7}, (_, i) => i)
  const edges = []
  for (const a of colors) for (const b of colors) if (a < b) edges.push((1 << a) | (1 << b))
  const allEdges = (1 << 21) - 1
  const permutations = []
  function permute(done, left) {
    if (!left.length) {
      const masks = Array.from({length: 128}, (_, mask) => colors.reduce((sum, c) => sum | ((mask >> c & 1) << done[c]), 0))
      permutations.push({masks, edges: edges.map(mask => edges.indexOf(masks[mask]))})
      return
    }
    for (const c of left) permute([...done, c], left.filter(x => x !== c))
  }
  permute([], colors)
  const seen = new Set()
  const representatives = []
  const shapeCounts = []
  const pop = n => n.toString(2).replace(/0/g, '').length
  for (let a = 0; a < 21; a++) for (let b = a+1; b < 21; b++) for (let c = b+1; c < 21; c++) {
    const holes = (1 << a) | (1 << b) | (1 << c)
    if (seen.has(holes)) continue
    const stabilizer = []
    for (const p of permutations) {
      const image = (1 << p.edges[a]) | (1 << p.edges[b]) | (1 << p.edges[c])
      seen.add(image)
      if (image === holes) stabilizer.push(p.masks)
    }
    const pairs = edges.filter((_, i) => (allEdges ^ holes) >> i & 1).sort((x,y) => x-y)
    const counts = colors.map(i => pairs.filter(mask => mask >> i & 1).length)
    const classes = new Map()
    let completions = 0
    for (let weak = 0; weak <= 7; weak++) {
      function generate(i, first, second, third) {
        if (i === 7) {
          if (first > second || second > third || [first, second, third].some(x => pop(x) < 3)) return
          completions++
          let key = Infinity
          let canonical
          for (const map of stabilizer) {
            const row = [map[first], map[second], map[third]].sort((x,y) => x-y)
            const k = (row[0]*128 + row[1])*128 + row[2]
            if (k < key) { key = k; canonical = row }
          }
          if (!classes.has(key)) classes.set(key, [...canonical, ...pairs])
          return
        }
        const required = 7 - (weak === i ? 1 : 0) - counts[i]
        for (let pattern = 0; pattern < 8; pattern++) if (pop(pattern) === required) {
          generate(i+1, first | ((pattern & 1) << i), second | ((pattern >> 1 & 1) << i), third | ((pattern >> 2 & 1) << i))
        }
      }
      generate(0, 0, 0, 0)
    }
    representatives.push(...classes.values())
    shapeCounts.push({holes, completions, classes:classes.size})
  }
  if (seen.size !== 1330 || shapeCounts.length !== 5 || representatives.length !== 351 ||
      shapeCounts.reduce((n, s) => n+s.completions, 0) !== 3102) throw Error("Incomplete census")
  return {shapeCounts, representatives}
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

const result = census()
let nodes = 0
let largest = 0
for (const rows of result.representatives) {
  const certificate = graphCertificate(rows)
  replay(rows, certificate)
  nodes += certificate.length
  largest = Math.max(largest, certificate.length)
}
if (nodes !== 18886 || largest !== 698) throw Error("Unexpected certificate totals")
console.log(result.shapeCounts)
console.log(`Verified ${result.representatives.length} representatives with ${nodes} nodes`)
