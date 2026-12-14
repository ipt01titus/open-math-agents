"""Exact finite tests of the arithmetic in the depth comparison.
These are synthetic local words, with no assumption of quasi-periodicity.
Use Python 3.9 or later without -O.
"""
from fractions import Fraction
from math import factorial, gcd
from itertools import product


def vp(x, p):
    assert x
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def away(x, p):
    return x // p**vp(x, p)


def actual(R, H, B, s, y, p):
    # B has a large prime-to-p part. All primes > H are excluded from
    # the local gcd, as they cannot occur in the comparison window.
    x = s*B+y
    assert x.denominator == 1
    x = int(x)
    x1, G, A, C = x, 1, 0, 0
    path, states = [], []
    for i in range(1, H+1):
        assert x == B*s+y and G*x == x1+A*B+C
        assert G*s == states[0][5]+A if states else True
        assert y.denominator == p**vp(y.denominator, p)
        g = gcd(x, i)
        assert away(g, p) == gcd(y.numerator, away(i, p))
        states.append((i, x, G, A, C, s, y))
        path.append(g)
        if g == 1:
            x += B+i+R
            y += i+R
            s += 1
            A += G
            C += G*(i+R)
        else:
            x //= g
            y /= g
            s /= g
            G *= g
    X = x1+A*B
    for i, z, g0, a, c, _, _ in states:
        assert (A-a) % g0 == 0
        assert X+c == g0*(z+B*((A-a)//g0))
    return X, path, G


def decode(R, H, X, y, p):
    G, C = 1, 0
    path = []
    for i in range(1, H+1):
        scale = p**vp(G, p)
        assert (X+C) % scale == 0
        g = gcd(y.numerator, away(i, p))*gcd((X+C)//scale, p**vp(i, p))
        path.append(g)
        if g == 1:
            y += i+R
            C += G*(i+R)
        else:
            y /= g
            G *= g
    return path


def words():
    seen = short = 0
    H = 48
    for p in [3, 5, 7, 11, 13]:
        for R, t, k, b in product(range(8, 39), range(6, 9), [1, 2, p+1], [-2,-1,0,1,2]):
            base = away(factorial(H), p)
            B = base*k*p**t
            assert p**t > H
            y = Fraction(1, p**b) if b > 0 else Fraction(p**(-b))
            n = (-pow(base*k, -1, p**b)) % (p**b) if b > 0 else k
            s = Fraction(n, p**(t+max(0,b)))
            X, path, G = actual(R, H, B, s, y, p)
            M = p**(vp(factorial(H), p)+1)
            assert path == decode(R, H, X % M, y, p)
            assert away(G, p) >= 2**(H//6)
            for i in range(0, H, 6):
                assert any(away(d,p) > 1 for d in path[i:i+6])
            if b == 0:
                # One more digit than the p-factors actually consumed.
                assert path == decode(R, H, X % p**(vp(G, p)+1), y, p)
                short += 1
            seen += 1
    print(f"Exact comparisons on {seen} synthetic words of length {H}")
    print(f"One-extra-digit checks on {short} seed-one words")


def seeds():
    cases = {}
    for p in [3,5,7]:
        T0 = away(factorial(60),p)
        for t in [5,6]:
            B = p**t*T0
            for u in range(12, 61):
                for v in range(6):
                    # Integer y0=u. Test every possible cancellation depth
                    # in this family via a rational input slope.
                    s0 = 1+Fraction(v,p**t)
                    x0 = int(s0*B+u)
                    g = gcd(x0,B)
                    assert away(g,p) == away(u,p)
                    if g == 1:
                        assert away(u,p) == 1 and x0 % p
                        kind = "addition at zero"
                    else:
                        y1 = Fraction(u,g)
                        if y1 == 1:
                            kind = "one"
                        elif y1.denominator == 1:
                            assert away(int(y1),p) == 1 and x0//g % p
                            kind = "positive power"
                        else:
                            assert y1.numerator == 1 and away(y1.denominator,p) == 1
                            kind = "reciprocal power"
                    cases[kind] = cases.get(kind,0)+1
    assert len(cases) == 4
    print("Center cases",sorted(cases.items()))


def capacities():
    for p in [3,5,7,11,13,17,23]:
        for m in range(1, 41):
            U = (p-1)*p**(m-1)
            assert 4*sum(p**(m-b) for b in range(1,m+1)) < 3*U
    # The bound used in the paper holds from H=128. Sum the rational
    # tail by the identity for geometric second moments on groups of four.
    H = 128
    # floor((K-2)/4)=n implies K <= 4n+5, at most four K per n.
    m = (2*H-1)//4
    # sum_{n>=m} (4n+5)^2 / 2^n
    tail = Fraction(2*(4*m+5)**2+16*(4*m+5)+96, 2**m)
    assert 4*9*tail < Fraction(1,4)
    print("280 fractional capacity checks and one exact tail estimate")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    words()
    seeds()
    capacities()
