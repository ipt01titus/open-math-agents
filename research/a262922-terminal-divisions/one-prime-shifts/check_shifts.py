"""Small exact regression tests for the one-prime-shift argument.
Run with python3 check_shifts.py. No claim about unbounded searches.
"""
from fractions import Fraction
from math import gcd


def test_residues():
    windows = pins = 0
    for p, H in [(23, 2), (31, 3), (47, 5), (101, 10)]:
        T0 = 2**6 * 3**3 * 5 * 7
        assert p > 8 * H and gcd(p, T0) == 1
        for r in range(2*H+1, p-2*H):
            B = T0 * (p + (r*pow(T0, -1, p)) % p)
            assert B % T0 == 0 and B % p == r
            assert all((B+i) % p for i in range(-2*H, 2*H+1))
            windows += 1
        # The unit-increment argument at an ordinary p-multiple
        for b in range(1, p):
            assert len({(7+k*b) % p for k in range(p)}) == p
        # For each fixed reduced s_1=n/q, enforce x_1=1/d+B*s_1 integral.
        for d in [1, p, p**2]:
            for q in [1, 3, p, 3*p, p**2, 3*p**2]:
                for n in range(1, 13):
                    if gcd(n, q) != 1:
                        continue
                    # B*n = -q/d (mod q) is exact when d divides q.
                    if q % d:
                        assert all((q+d*B*n) % (d*q) for B in range(2*p))
                        continue
                    base = (-(q//d)*pow(n, -1, q)) % q
                    choices = [base + k*q for k in range(4)]
                    assert all((Fraction(1, d)+B*Fraction(n, q)).denominator == 1
                               for B in choices)
                    if d > 1:
                        assert q % d == 0 and len({B % d for B in choices}) == 1
                    elif q % p == 0:
                        assert all(B % p == 0 for B in choices)
                    pins += 1
    print(f"CRT windows {windows}, slope/residue cases {pins}")


def test_lifts():
    checks = 0
    for p, a in [(3, 6), (7, 4), (17, 3), (41, 2)]:
        P = p**a
        costs = [sum(B % (p**b) == 1 for B in range(P)) for b in range(1, a+1)]
        assert (p-1)*sum(costs) == P-1
        for K in range(2, 141):
            threshold = 2**((K-2)//4)
            count = sum(6*K*gcd(B-K, P) >= threshold for B in range(P))
            assert count*threshold <= 6*K*P
            checks += 1
    print(f"Prime-power lift counts {checks}")


def test_projection():
    # Direct rational iteration compared with the integer representation.
    checks = 0
    for R in range(4, 35):
        for p in (37, 101):
            for b in range(3):
                d = p**b
                z, G, A = 1, 1, 0
                y = Fraction(1, d)
                start = Fraction(7, 3*R)
                s = start
                for i in range(1, p):
                    assert d*y == z and y.denominator == d
                    assert G*s == start + A
                    g = gcd(z, i)
                    assert g == gcd(y.numerator, i)
                    if g == 1:
                        A += G
                        z += d*(i+R)
                        y += i+R
                        s += 1
                    else:
                        G *= g
                        z //= g
                        y /= g
                        s /= g
                    checks += 1
    print(f"Projected rational transitions {checks}")


def test_candidates():
    cases = pairs = narrow = 0
    for R in range(4, 513):
        y, G, A = 1, 1, 0
        prior = []
        for i in range(1, 1025):
            cases += 1
            assert G >= 2**((i-1)//4)
            c = G*y-i*A
            if 0 < c < 6*i:
                start = Fraction(c, i)
                assert (start + A)/G == Fraction(y, i)
                for j, old, product in prior:
                    if old != start:
                        assert (product <= abs(old-start)*i*j
                                and product < 6*i*j)
                        pairs += 1
                prior.append((i, start, G))
                if R >= 8 and (R-7)*c < i < R*c:
                    assert start.denominator >= R-6
                    narrow += 1
            g = gcd(y, i)
            if g == 1:
                y += i+R
                A += G
            else:
                y //= g
                G *= g
    assert pairs > 0
    print(f"Seed-one offsets {cases}, pairs of distinct slopes {pairs}")
    print(f"Inverse-window candidates for R=8..512, j=1..1024: {narrow}")
    assert narrow == 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all assertions")
    test_residues()
    test_lifts()
    test_projection()
    test_candidates()
