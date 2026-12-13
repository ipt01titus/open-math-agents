// Finite checks for PNPNandOrderedWidth4.md
// Run with node check_ordered_width4.mjs. No packages or network needed.
// Composition here is in reading order. The map u is applied before v.

function check(ok, message) {
  if (!ok) throw new Error(message)
}
function maps(n, m) {
  return Array.from({length: m ** n}, (_, v) =>
    Array.from({length: n}, (_, i) => Math.floor(v / m ** i) % m))
}
const rank = u => new Set(u).size
const mul = (u, v) => u.map(i => v[i])
const eq = (u, v) => u.length === v.length && u.every((x, i) => x === v[i])
const S = n => maps(n, n).filter(u => rank(u) === n)
const inv = u => u.map((_, i) => u.indexOf(i))

function run() {
  const counts = {}
  // An overlap of two prefix images forces the relative orientation
  // to have the same value for every admissible continuation.
  for (const w of [3, 4]) {
    const pairs = maps(2, w).filter(u => rank(u) === 2)
    let total = 0, variable = 0
    for (const a of pairs) for (const b of pairs) {
      const signs = new Set()
      for (const end of maps(w, 2)) {
        const p = mul(a, end), q = mul(b, end)
        if (rank(p) === 2 && rank(q) === 2) {
          signs.add(p[0] ^ q[0])
          total++
        }
      }
      if (signs.size > 1) variable++
    }
    check(w === 3 ? variable === 0 : variable > 0, 'pair intersection')
    counts['prefixPairsAndSuffixes' + w] = total
    counts['pairsWithVariableRelativeSign' + w] = variable
  }

  // All length-four sequences on three labels.
  const tr = maps(3, 3)
  const id3 = [0, 1, 2]
  let resetCount = 0
  const ranks = tr.map(rank)
  const idx = u => u[0] + 3*u[1] + 9*u[2]
  const prod = tr.map(u => tr.map(v => idx(mul(u, v))))
  for (let i = 0; i < tr.length ** 4; i++) {
    let whole = idx(id3), recent = idx(id3), witness = false, code = i
    for (let j = 0; j < 4; j++) {
      const v = code % 27
      code = Math.floor(code / 27)
      whole = prod[whole][v]
      recent = prod[recent][v]
      if (ranks[v] < 3) {
        witness = witness || ranks[recent] === 1
        recent = v
      }
    }
    check((ranks[whole] === 1) === witness, 'minimal reset')
    if (witness) resetCount++
  }
  counts.lengthFourWords = tr.length ** 4
  counts.rankOneWords = resetCount

  // S4 group chain. The kernel on the three perfect matchings is V4.
  const s4 = S(4)
  function parity(u) {
    let v = 0
    for (let i = 0; i < u.length; i++)
      for (let j = 0; j < i; j++) v ^= +(u[j] > u[i])
    return v
  }
  function induced(u) {
    return [1, 2, 3].map(i => (u[0] ^ u[i]) - 1)
  }
  const id4 = [0, 1, 2, 3]
  const ker = s4.filter(u => eq(induced(u), id3))
  check(ker.length === 4 && ker.every(u => !parity(u) && eq(mul(u,u), id4)), 'V4')
  check(new Set(s4.filter(u => !parity(u)).map(u => induced(u).join())).size === 3, 'A4/V4')
  for (const u of s4) for (const v of s4) {
    check(eq(induced(mul(u,v)), mul(induced(u),induced(v))), 'matching action')
    check((parity(u) ^ parity(v)) === parity(mul(u,v)), 'sign')
  }

  // All two-position baseline/alternative pairs, all flip masks.
  const idx4 = u => u[0] + 4*u[1] + 16*u[2] + 64*u[3]
  const loc = new Map(s4.map((u,i) => [idx4(u),i]))
  const table = s4.map(u => s4.map(v => loc.get(idx4(mul(u,v)))))
  const inverse = s4.map(u => loc.get(idx4(inv(u))))
  const ids = s4.map((_,i) => i)
  let cases = 0
  for (const a of ids) for (const b of ids)
    for (const c of ids) for (const e of ids) {
      const da = table[table[table[inverse[b]][inverse[a]]][c]][b]
      const db = table[inverse[b]][e]
      for (let mask = 0; mask < 4; mask++) {
        let z = table[a][b]
        if (mask & 1) z = table[z][da]
        if (mask & 2) z = table[z][db]
        check(z === table[mask & 1 ? c : a][mask & 2 ? e : b], 'ordered increments')
        cases++
      }
    }
  counts.suffixIdentities = cases

  // Deliberately loose asymptotic constants.
  const c = 2 ** -23, eta = 2 ** -100, D = 2 ** 108
  const gamma = eta * Math.log(2) / 4
  const a = 4 / Math.expm1(gamma)
  check(c * 2 ** 30 / 8 > 2 && eta < c/2, 'drop slack')
  check(2 ** 30 * eta * Math.log(Math.E / (c*eta)) < 1e-12, 'compatibility slack')
  check(D >= 16 + 4*a && 4*a/D + a*a/(D*(D-1)/2) <= a/2, 'tree moment')
  check(1/162 - 5/10000 > 1/256, 'dimension slack')
  counts.slackChecks = 4
  return counts
}

console.log(JSON.stringify(run(), null, 2))
