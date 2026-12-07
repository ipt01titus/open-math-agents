"""Independent small-cube truth tables, last-anchor checks and long mixed-order pairs."""
from itertools import combinations, product
from random import Random

from scan_conditional_marginals import mask_pair, nonlinear_one_below
from scan_fixed_immunity_gap import affine_cells, anchor_cells, highest_support, intersection, quarter_immunity
from scan_permutation_text import runs
from scan_quadratic_joint import affine_space

rng = Random(27262979)


def table_scan(m, accepted):
    """Compile a truth set by residuals, or reject if a layer needs four states."""
    residuals = [frozenset(accepted)]
    rows = []
    for i in range(m):
        cols = [[], []]
        targets = []
        if i == m - 1:
            targets = [frozenset({0}), frozenset()]
        for subset in residuals:
            for b in (0, 1):
                child = frozenset(w >> 1 for w in subset if w & 1 == b)
                if child not in targets:
                    targets.append(child)
                cols[b].append(targets.index(child))
        if len(targets) > 3:
            return None
        rows.append((i, tuple(tuple(col + [0] * (3 - len(col))) for col in cols)))
        residuals = targets
    return rows


def immune(m, accepted, t):
    for coords in combinations(range(m), t):
        mask = sum(1 << i for i in coords)
        counts = {}
        for w in accepted:
            counts[w & mask] = counts.get(w & mask, 0) + 1
        if len(counts) != 1 << t or any(v * 4 != 1 << (m - t) for v in counts.values()):
            return False
    return True


def accepts_cell(cell, word):
    return all(bin(mask & word).count("1") % 2 == rhs for mask, rhs in cell)


def audit_partition(cells, m, accepted):
    for w in range(1 << m):
        assert sum(accepts_cell(cell, w) for cell in cells) == int(w in accepted)


def renamed(scan, perm, flip=0):
    return [(perm[i], (cols[1], cols[0]) if flip >> perm[i] & 1 else cols) for i, cols in scan]


def audit_joint(a, b, t, expected):
    total, word = intersection(a, b, t)
    assert total == expected and (word is None) == (expected == 0)
    if word is not None:
        assert runs(a, word) and runs(b, word)


table_cases = word_checks = pairs = 0
for m in (2, 3, 4):
    for accepted in combinations(range(1 << m), 1 << (m - 2)):
        a = table_scan(m, accepted)
        if a is None:
            continue
        words = set(accepted)
        order = max(t for t in range(m + 1) if immune(m, words, t))
        assert quarter_immunity(a) == order
        for t in range((m - 1)//2 + 1):
            if not immune(m, words, t):
                continue
            audit_partition(affine_cells(a, t), m, words)
            table_cases += 1
            word_checks += 1 << m
            if t or table_cases % 19 == 0:
                perm = rng.sample(range(m), m)
                b = renamed(a, perm, rng.randrange(1 << m))
                audit_joint(a, b, t, sum(runs(b, w) for w in words))
                pairs += 1
print("exhaustive small truth tables, word/partition comparisons, mixed pairs:", table_cases, word_checks, pairs)

# Arbitrarily long last-anchor tails, with distinct tags carried by one parity class.
# Random transitions obey the parity invariant. The final output selects a tag.
tail_checks = 0
for m in range(2, 11):
    for _ in range(16):
        rows = []
        split = 0
        for i in range(m):
            nxt = rng.randrange(2)
            cols = []
            for bit in (0, 1):
                col = []
                for q in range(3):
                    h = split if q < 2 else 1 ^ split
                    col.append(rng.randrange(2) if h ^ bit == nxt else 2)
                cols.append(tuple(col))
            rows.append((i, tuple(cols)))
            split = nxt
        cells = list(anchor_cells(rows, {}, {0: (0, 0)}))
        accepted = {w for w in range(1 << m) if runs(rows, w)}
        audit_partition(cells, m, accepted)
        tail_checks += 1 << m
print("parity-layer partition comparisons:", tail_checks)

# Reconstruct entire restricted Walsh spectra independently. Pin sets and live
# sets vary, including constants and nonlinear functions of high degree.
support_checks = recognition_checks = 0
for m in range(2,9):
    for _ in range(32):
        order = rng.sample(range(m), m)
        rows = [(i, tuple(tuple(rng.randrange(3) for q in range(3))
                          for b in (0,1))) for i in order]
        pins = {i: rng.randrange(2) for i in order if rng.randrange(4) == 0}
        live = {q for q in range(3) if rng.randrange(2)}
        free_mask = sum(1 << i for i in order if i not in pins)
        values = {}
        accepted = set()
        for w in range(1 << m):
            state = 0
            for i, cols in rows:
                state = cols[w >> i & 1][state]
            if state == 0:
                accepted.add(w)
            if all(w >> i & 1 == b for i,b in pins.items()):
                flip = bin(w & free_mask).count("1") % 2
                values[w] = (1 if state in live else -1) * (-1 if flip else 1)
        spectrum = {mask: sum(v * (-1)**(bin(w & mask).count("1") % 2)
                              for w,v in values.items())
                    for mask in range(1 << m) if not mask & ~free_mask}
        mask, degree = highest_support(rows, pins, live)
        assert spectrum[mask] and bin(mask).count("1") == degree
        assert degree == max(bin(s).count("1") for s,v in spectrum.items() if v)
        support_checks += 1
        expected = (max(t for t in range(m + 1) if immune(m, accepted, t))
                    if 4 * len(accepted) == 1 << m else None)
        assert quarter_immunity(rows) == expected
        recognition_checks += 1
print("restricted maximum-monomial and additional recognition checks:", support_checks, recognition_checks)

nonlinear_pairs = 0
for ell in range(2, 7):
    m = 2 * ell + 1
    a = nonlinear_one_below(ell)
    words = {w for w in range(1 << m) if runs(a, w)}
    audit_partition(affine_cells(a, ell - 1), m, words)
    for _ in range(12):
        b = renamed(a, rng.sample(range(m), m), rng.randrange(1 << m))
        audit_joint(a, b, ell - 1, sum(runs(b, w) for w in words))
        nonlinear_pairs += 1
print("nonlinear mixed-order pairs checked by direct enumeration:", nonlinear_pairs)

# Distinct, arbitrary small cores with the two parity pads of the earlier reduction.
# The core can be nonlinear, and its common count is multiplied by 2^(2L-2).
long_case_rng_state = rng.getstate()
mask_cases = 0
for h in range(2, 9):
    for length in (1, 2, 4):
        cores = []
        for side in range(2):
            coords = rng.sample(range(h), h)
            cores.append([(i, tuple(tuple(rng.randrange(3) for q in range(3))
                                    for b in (0,1))) for i in coords])
        a, b = mask_pair(*cores, length)
        expected = sum(runs(cores[0], w) and runs(cores[1], w) for w in range(1 << h))
        audit_joint(a, b, length - 1, expected << (2 * length - 2))
        mask_cases += 1
print("padded arbitrary-core pairs checked via independent core counts:", mask_cases)

# A long nonlinear instance. Independent oracle: fix each of the three control
# bits on each side. What remains on that side are the two original block parities.
def nonlinear_oracle(order, ell, flip):
    l = ell - 1
    controls = order[l:l+3]
    blocks = (order[:l], order[l+3:])
    out = []
    for z1,z2,z3 in product((0,1), repeat=3):
        eqs = [(1 << i, z ^ (flip >> i & 1)) for i,z in zip(controls, (z1,z2,z3))]
        for coords, bit in zip(blocks, (z1, (z1 | z2) ^ z3)):
            mask = sum(1 << i for i in coords)
            eqs.append((mask, bit ^ (bin(mask & flip).count("1") % 2)))
        out.append(eqs)
    return out

rng.setstate(long_case_rng_state)
ell = 50
m = 2 * ell + 1
order = list(range(m))
perm = rng.sample(order, m)
flip = rng.getrandbits(m)
a = nonlinear_one_below(ell)
b = renamed(a, perm, flip)
total = 0
for left in nonlinear_oracle(order, ell, 0):
    for right in nonlinear_oracle(perm, ell, flip):
        solution = affine_space(m, left + right)
        if solution is not None:
            total += 1 << len(solution[1])
assert quarter_immunity(a) == quarter_immunity(b) == 49
audit_joint(a, b, None, total)
audit_joint(a, a, 49, 1 << 99)
audit_joint(a, renamed(a, order, 1), 49, 0)
print("101-bit nonlinear mixed count:", total, "partition sizes:", len(affine_cells(a,49)), len(affine_cells(b,49)))

# Vacuous or false promises: inconsistent fixed-suffix density must be caught.
try:
    affine_cells([(i, ((0,1,2),(0,1,2))) for i in range(5)], 1)
except ValueError:
    pass
else:
    raise AssertionError("constant-true scan passed the quarter cut")
