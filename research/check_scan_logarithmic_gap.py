"""Direct truth tables, sparse spectra, scalar updates and growing-gap instances."""
from itertools import combinations
from random import Random

from scan_conditional_marginals import mask_pair, middle_template, nonlinear_one_below
from scan_fixed_immunity_gap import intersection as previous_intersection, quarter_immunity
from scan_logarithmic_gap import (affine_pullback, intersection, joint_terms, mass,
                                  reached_by_layer, scan_terms, sparse_spectrum)
from scan_permutation_text import runs

rng = Random(1771892)


def evaluate(terms, word):
    return sum(coeff * (-1)**(bin(mask & word).count("1") % 2)
               for (pins, ones, mask), coeff in terms.items() if word & pins == ones)


def from_words(m, words):
    """Canonical prefix residuals, with accepting terminal residual in state zero."""
    layers = [sorted({frozenset(w >> j for w in words if w % (1 << j) == x)
                      for x in range(1 << j)}, key=lambda r: tuple(sorted(r)))
              for j in range(m)]
    if any(len(layer) > 3 for layer in layers):
        return None
    layers.append([frozenset({0}), frozenset()])
    rows = []
    for j in range(m):
        cols = []
        for bit in (0, 1):
            col = [layers[j+1].index(frozenset(v >> 1 for v in r if v & 1 == bit))
                   for r in layers[j]]
            cols.append(tuple(col + [0] * (3-len(col))))
        rows.append((j, tuple(cols)))
    return rows


def check_count(a, b, expected, t=None):
    count, word = intersection(a, b, t)
    assert count == expected
    assert (word is None) == (count == 0)
    if word is not None:
        assert runs(a, word) and runs(b, word)


def rename(a, order, flip):
    return [(order[i], tuple(reversed(cols)) if flip >> order[i] & 1 else cols) for i, cols in a]


table_orders = word_checks = exhaustive_pairs = 0
for m in (2, 3, 4):
    for words in combinations(range(1 << m), 1 << (m-2)):
        a = from_words(m, words)
        if a is None:
            continue
        for t in range(quarter_immunity(a)+1):
            terms = scan_terms(a,t)
            for w in range(1 << m):
                assert evaluate(terms,w) == int(w in words)
            table_orders += 1
            word_checks += 1 << m
            b = rename(a, rng.sample(range(m),m), rng.randrange(1 << m))
            check_count(a,b,sum(runs(b,w) for w in words),t)
            exhaustive_pairs += 1
print("representable small table/order cases, individual evaluations, pair counts:",
      table_orders,word_checks,exhaustive_pairs)

# Check unrestricted hidden-state transport even outside the degree promise.
pull_words = spectrum_checks = 0
for n in range(1,9):
    for trial in range(24):
        coords = rng.sample(range(n),n)
        rows = [(i, tuple(tuple(rng.randrange(3) for q in range(3)) for b in (0,1))) for i in coords]
        live, target = rng.randrange(1,7), rng.randrange(3)
        reached = reached_by_layer(rows)
        obs = affine_pullback(rows,live,target,reached)
        spectrum = sparse_spectrum(rows,live,3)
        values = []
        for w in range(1 << n):
            q = 0
            for i, cols in rows:
                q = cols[(w >> i) & 1][q]
            assert evaluate(obs,w) == int(q == target)
            values.append((live >> q) & 1)
        # Sum and difference butterfly computes the full spectrum independently.
        step = 1
        while step < len(values):
            for p in range(0,len(values),2*step):
                for i in range(p,p+step):
                    a,b = values[i],values[i+step]
                    values[i],values[i+step] = a+b,a-b
            step *= 2
        assert {s: v * (1 << n) for s,v in spectrum.items()} == {
            s:v for s,v in enumerate(values) if v}
        pull_words += 1 << n
        spectrum_checks += 1
print("hidden-state truth evaluations, complete Walsh spectra:",pull_words,spectrum_checks)

# Pinned joint counts exercise exact signed cancellation and arbitrary physical pin sets.
subcubes = 0
for ell in range(2,6):
    m = 2*ell+1
    a = nonlinear_one_below(ell)
    b = rename(a,rng.sample(range(m),m),rng.randrange(1 << m))
    both = joint_terms(scan_terms(a),scan_terms(b))
    words = [w for w in range(1 << m) if runs(a,w) and runs(b,w)]
    for _ in range(60):
        pins = rng.randrange(1 << m)
        ones = pins & rng.randrange(1 << m)
        assert mass(both,m,pins,ones) == sum(w & pins == ones for w in words)
        subcubes += 1
    check_count(a,b,len(words))
    check_count(a,rename(a,list(range(m)),1),0)
print("cross-order subcube counts:",subcubes)

# At h core bits and L=2^h bits per pad, d=h+1=Theta(log m) exactly.
# Each side forces the other pad to be even: L pins can kill its density.
for h in (3,4,5,6,7,8):
    l = 1 << h
    first = [(i,((0,1,2),(1,2,0))) for i in range(h)]   # weight 0 mod 3
    coords = rng.sample(range(h),h)
    second = []
    for j,i in enumerate(coords):   # no adjacent 1s in this order
        cols = ((0,0,2),(1,2,2))
        if j == h-1:
            cols = tuple(tuple(0 if q < 2 else 2 for q in col) for col in cols)
        second.append((i,cols))
    a,b = mask_pair(first,second,l)
    core_count = sum(runs(first,w) and runs(second,w) for w in range(1 << h))
    assert quarter_immunity(a) == quarter_immunity(b) == l-1
    check_count(a,b,core_count << (2*l-2))
    print("m, measured d, core count, power of two multiplying core count:",
          len(a), len(a)-2*(l-1)-1, core_count, 2*l-2)

# In a logarithmic-gap family, force a nonzero core bit or give the cores incompatible demands.
h, l = 6, 64
def first_bit_core(required):
    rows = [(0, tuple((0,0,0) if b == required else (1,1,1) for b in (0,1)))]
    return rows + [(i, ((0,1,2),(0,1,2))) for i in range(1,h)]
for requirement in (0,1):
    a,b = mask_pair(first_bit_core(1),first_bit_core(requirement),l)
    check_count(a,b,0 if requirement == 0 else 1 << (h-1+2*l-2))
print("134-bit incompatible and nonzero-witness core tests:",2)

# The old partition algorithm and the signed representation use different counting methods.
for _ in range(16):
    a = nonlinear_one_below(7)
    order = rng.sample(range(15),15)
    b = middle_template(order, rng.randrange(2), rng.randrange(2))
    check_count(a,b,previous_intersection(a,b)[0])
print("previous-solver comparisons:",16)
