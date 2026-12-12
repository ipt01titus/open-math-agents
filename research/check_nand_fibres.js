// Run with Node.js. Exhaustive checks of the finite Boolean-cube statements
// in PNPNandAdaptiveDegree.md. No enumeration here is an asymptotic proof.
function verify(m, p) {
  const size = 1 << m;
  const weight = Array.from({length: size}, (_, i) =>
    i.toString(2).split("1").length - 1);
  let tests = 0, tight = 0, indicators = 0;
  for (let word = 0; word < p**size; ++word) {
    const value = new Uint8Array(size);
    let code = word, degree = 0;
    for (let mask = 0; mask < size; mask++) {
      value[mask] = code % p;
      code = Math.floor(code / p);
      if (value[mask] !== 0) degree = Math.max(degree, weight[mask]);
    }
    // Subset zeta transform evaluates all multilinear monomials at once.
    for (let bit = 1; bit < size; bit *= 2) {
      for (let i = 0; i < size; ++i) {
        if (i & bit) value[i] = (value[i] + value[i ^ bit]) % p;
      }
    }
    const support = value.reduce((s, y) => s + (y !== 0), 0);
    if (support && support < 2**(m-degree)) throw Error("support");
    if (support === 2**(m-degree)) tight++;
    if (support === 1) indicators++;
    const D = degree * (p-1);
    for (let x = 0; x < size; x++) {
      const fibre = value.reduce((s, y) => s + (y === value[x]), 0);
      if (fibre < 2**(m-D)) throw Error("fibre");
      if (D < m) {
        for (let free = 1; free < size; free++) {
          if (weight[free] !== D+1) continue;
          let sub = free;
          while (sub && value[x ^ sub] !== value[x]) sub = (sub-1) & free;
          if (!sub) throw Error("no partner on subcube");
        }
      }
      tests++;
    }
  }
  return {m,p,polynomials:p**size,tests,tight,indicators};
}
const results = [verify(4,2),verify(3,3),verify(2,5)];
console.table(results);
