"""Deterministic checks against full word enumeration and the parsimonious CNF compiler."""
from itertools import product
from random import Random

from scan_marginal_deficit import balanced, common_word, complementary, defects, gate, marginal, pad
from scan_permutation_text import runs
from scan_period_interface import periods
from scan_unique_isolation import compile_isolated


def sample(m, rng):
    order = list(range(m))
    rng.shuffle(order)
    return [(i, tuple(tuple(rng.randrange(3) for _ in range(3)) for _ in range(2))) for i in order]


def singleton(m, word):
    return [(i, tuple((0 if bit == ((word >> i) & 1) else 1, 1, 1) for bit in (0, 1)))
            for i in range(m)]


def check_pair(a, b, rng):
    m = len(a)
    words = range(1 << m)
    aa, bb = ({x for x in words if runs(scan, x)} for scan in (a, b))
    holes = set(words) - aa - bb
    common = aa & bb
    assert set(defects(a, b)) == (holes | common)
    assert marginal(a) == len(aa) and marginal(b) == len(bb)
    for use_periods in (True, False):
        w = common_word(a, b, use_periods)
        assert (w is None and not common) or w in common
    for _ in range(4):
        mask = rng.randrange(1 << m)
        value = rng.randrange(1 << m) & mask
        assert complementary(a, b, mask, value) == all(x & mask != value for x in holes | common)
    a1, b1 = balanced(gate(a)), balanced(gate(b))
    assert marginal(a1) == marginal(b1) == 1 << (m+1)
    count = sum(runs(a1,x) and runs(b1,x) for x in range(1 << (m+2)))
    assert count == (1 << (m+1)) - len(aa) - len(bb) + 2*len(common)
    assert all(runs(a1, x | (3 << m)) and runs(b1, x | (3 << m)) for x in words)
    e, f = pad(gate(a), 2, True), pad(gate(b), 2, False)
    assert {x for x in range(1 << (m+3)) if runs(e,x) and runs(f,x)} == common


def main():
    rng = Random(20261207)
    pairs = 0
    for m in range(9):
        for _ in range(30):
            check_pair(sample(m, rng), sample(m, rng), rng)
            pairs += 1
    # Every pair of Boolean functions on two bits fits width three. Encode truth
    # values in the transitions directly; try both physical orders independently.
    def two(f, order):
        cols = tuple(tuple(0 if f & (1 << ((q << order[0]) | (bit << order[1]))) else 1
                           for q in (0, 1, 0)) for bit in (0, 1))
        return [(order[0], ((0,0,0),(1,1,1))), (order[1],cols)]
    for fa, fb, oa, ob in product(range(16), range(16), (0,1), (0,1)):
        check_pair(two(fa,(oa,1-oa)), two(fb,(ob,1-ob)), rng)
        pairs += 1
    formulas = [[(1,),(-1,)], [(1,)], [(1,-2),(2,)], [], [()]]
    for clauses in formulas:
        solutions = sum(all(any(bool(a & (1 << (abs(l)-1))) == (l > 0) for l in c) for c in clauses)
                        for a in range(4))
        (a,b), _ = compile_isolated(2,clauses,[])
        a,b = gate(a),gate(b)
        r = len(a)
        left,right = pad(a,9*r,True),pad(b,9*r,False)
        assert len(left)==10*r and len(right)==10*r
        half = 1 << (10*r-1)
        assert 0 <= marginal(left)-half <= 1 << r
        assert 0 <= half-marginal(right) <= 1 << r
        assert 0 <= 2*half-marginal(left)-marginal(right) <= 1 << r
        for x in range(1 << r):
            assert (runs(left,x) and runs(right,x)) == (runs(a,x) and runs(b,x))
        aa,bb=balanced(a),balanced(b)
        cnt=sum(runs(aa,x) and runs(bb,x) for x in range(1 << (r+1)))
        assert cnt + marginal(a) + marginal(b) == (1 << r) + 2*solutions
    # Both individually balanced and aperiodic, despite reading 65 bits.
    a=balanced(singleton(64,3))
    for v in (3,7):
        base=singleton(64,v)
        b=balanced(base)
        # Complement the selector orientation in its final transition.
        i,cols=b[-1]
        b[-1]=(i, (cols[1],cols[0]))
        assert not periods(a) and not periods(b)
        w=common_word(a,b)
        assert (w is None) if v==3 else (w is not None and runs(a,w) and runs(b,w))
    print(f"{pairs} scanner pairs: 1024 exhaustive two-bit encoding pairs plus 270 seeded pairs (0-8 bits).")
    print(f"{2*pairs} witness/decision checks, {4*pairs} subcube complement checks; exact defect sets, padding and balanced-count identities verified.")
    print(f"{len(formulas)} independent CNF counts, 90%-exponent padding bounds, and two 65-bit zero-period cases passed.")


if __name__ == "__main__":
    main()
