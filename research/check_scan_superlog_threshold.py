"""Independent finite checks of exact-shell padding, verified recovery and tensor rank."""
from itertools import combinations
from random import Random

from scan_fixed_immunity_gap import quarter_immunity
from scan_permutation_text import runs
from scan_unique_isolation import compile_isolated
from scan_superlog_threshold import (clamp_gap, equality_pair, pad_at_gap, select_length,
                                     verified_shell_search)

rng = Random(1773379)


def tiny_table(h, table, reverse=False):
    coords = list(reversed(range(h))) if reverse else list(range(h))
    if h == 1:
        return [(coords[0], tuple((0 if table >> b & 1 else 2,)*3 for b in (0,1)))]
    assert h == 2
    return [(coords[0], ((0,0,2),(1,1,2))),
            (coords[1], tuple(tuple(0 if table >> (q+2*b) & 1 else 2 for q in (0,1))+(2,)
                              for b in (0,1)))]


pairs = word_comparisons = pin_checks = 0
for h in (1,2):
    for tab_a in range(1 << (1 << h)):
        for tab_b in range(1 << (1 << h)):
            a = tiny_table(h,tab_a)
            b = tiny_table(h,tab_b,True)
            original = [runs(a,w) and runs(b,w) for w in range(1 << h)]
            for m in range(h+2,h+7):
                for d in range(h+1,m):
                    if (m-d+1) % 2:
                        continue
                    p,q = pad_at_gap(a,b,m,d)
                    L = (m-d+1)//2
                    assert quarter_immunity(p) == quarter_immunity(q) == L-1
                    assert m-2*(L-1)-1 == d
                    count = 0
                    U, V = (1 << L)-1, ((1 << L)-1) << L
                    for w in range(1 << m):
                        pads = w >> (d-1)
                        agree = original[w % (1 << h)] and not (
                            bin(pads & U).count('1') % 2 or bin(pads & V).count('1') % 2)
                        assert (runs(p,w) and runs(q,w)) == agree
                        count += agree
                        word_comparisons += 1
                    assert count == sum(original) * 2**(m-h-2)
                    if tab_a == 1 and tab_b == 2:
                        # Check conditional densities without a Walsh algorithm.
                        for side in (p,q):
                            good = [w for w in range(1 << m) if runs(side,w)]
                            for js in combinations(range(m),L-1):
                                mask = sum(1 << j for j in js)
                                hist = {}
                                for w in good:
                                    hist[w & mask] = hist.get(w & mask,0) + 1
                                assert len(hist) == 1 << (L-1)
                                assert all(4*v == 1 << (m-L+1) for v in hist.values())
                                pin_checks += len(hist)
                    pairs += 1
print("exact-gap table pairs, word checks, explicit conditional counts:",pairs,word_comparisons,pin_checks)

# Wrong guesses may be adversarial. Only a fully checked original word is trusted.
trials = 0
for good_d in (3,5,7):
    for wrong in (False,True,None):
        for tab_a in range(16):
            for tab_b in (0,3,8,15):
                a,b = tiny_table(2,tab_a), tiny_table(2,tab_b,True)
                def decide(p,q):
                    delta = len(p) - 2*quarter_immunity(p) - 1
                    if delta != good_d:
                        return rng.choice((False,True)) if wrong is None else wrong
                    return any(runs(p,w) and runs(q,w) for w in range(1 << len(p)))
                got = verified_shell_search(a,b,8,decide)
                exists = any(runs(a,w) and runs(b,w) for w in range(4))
                assert (got is not None) == exists
                if got is not None:
                    assert runs(a,got) and runs(b,got)
                trials += 1
print("verified unknown-shell searches:",trials)

# Impose restrictions giving an identity submatrix on k+2 bits for L>=2,
# and on k bits for L=1. Test every entry, including all off-diagonal pairs.
entries = small_masses = 0
for k in range(6):
    for ignored in (0,1):
        h = 2*k+ignored
        for L in (1,2,3):
            m,d = h+2*L,h+1
            a,b = equality_pair(m,d)
            s = k+2 if L >= 2 else k
            low = (1 << k)-1
            for x in range(1 << s):
                for y in range(1 << s):
                    w = (x & low) | ((y & low) << k)
                    if L >= 2:
                        for idx in (0,1):
                            start = h + idx*L
                            w |= ((x >> (k+idx)) & 1) << start
                            w |= ((y >> (k+idx)) & 1) << (start+1)
                    assert (runs(a,w) and runs(b,w)) == (x == y)
                    entries += 1
            if m <= 13:
                assert sum(runs(a,w) and runs(b,w) for w in range(1<<m)) == 1 << (m-k-2)
                small_masses += 1
print("identity-submatrix entries, full equality counts:",entries,small_masses)

# Walsh eigenvalues of the restricted single-scan XOR matrix; an integral
# butterfly is also an independent rank calculation on these finite examples.
spectra = 0
for k in range(6):
    h, L = 2*k, 2
    a, _ = equality_pair(h+2*L,h+1)
    low = (1 << k)-1
    values = []
    for delta in range(1 << (k+2)):
        w = ((delta & low) << k) | (((delta >> k)&1) << (h+1)) | (((delta >> (k+1))&1) << (h+L+1))
        values.append(int(runs(a,w)))
    step = 1
    while step < len(values):
        for base in range(0,len(values),2*step):
            for j in range(base,base+step):
                v,w = values[j],values[j+step]
                values[j], values[j+step] = v+w, v-w
        step *= 2
    assert sum(v != 0 for v in values) == 2*(1+(1 << k)-int(k == 1))
    spectra += 1
print("single-scan XOR-matrix ranks:",spectra)

# End-to-end source reductions, including an unused variable, an empty clause,
# contradictory unit clauses, a ternary clause and a satisfiable forced bit.
formula_cases = 0
for n, clauses in [(2,[]),(1,[()]),(1,[(1,),(-1,)]),(3,[(1,-2,3),(-1,2)]),(2,[(1,)])]:
    (a,b),_ = compile_isolated(n,clauses,[])
    h = len(a)
    expected = sum(all(any(bool(w >> (abs(lit)-1) & 1) == (lit > 0) for lit in clause)
                       for clause in clauses) for w in range(1 << n))
    for ignored in (0,2):
        for L in (1,2):
            m,d = h+ignored+2*L, h+ignored+1
            u,v = pad_at_gap(a,b,m,d)
            assert quarter_immunity(u) == quarter_immunity(v) == L-1
            assert sum(runs(u,w) and runs(v,w) for w in range(1 << m)) == expected << (m-h-2)
            formula_cases += 1
print("CNF-to-exact-gap counts:",formula_cases)


def logstar(m):
    height = 0
    while m > 1:
        m = (m-1).bit_length()
        height += 1
    return height

numeric = 0
for h in (3,11,43,100,511,1024,4096):
    for cap in (lambda m: (m.bit_length()-1)*logstar(m),
                lambda m: (m.bit_length()-1)*(logstar(m) + (3 if m.bit_length()%2 else 0))):
        m,e = select_length(h,cap)
        assert cap(m) >= h+1 and all(cap(h+(1<<j)) < h+1 for j in range(1,e))
        d = clamp_gap(m,cap(m))
        assert h+1 <= d <= m-1 and (m-1-d)%2 == 0
        assert d == m-1 or 0 <= cap(m)-d <= 1
        numeric += 1
print("symbolic padding schedules, including nonmonotone caps:",numeric)

m,d = 256,65
a,b = equality_pair(m,d)
assert quarter_immunity(a) == quarter_immunity(b) == 95
assert runs(a,0) and runs(b,0)
assert not (runs(a,1) and runs(b,1))
print("256-bit example: measured gap 65; proven joint product count 2^34; common words 2^222")
