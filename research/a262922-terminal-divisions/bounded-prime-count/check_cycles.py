#!/usr/bin/env python3
"""Exact search for a mixed affine cycle at specified periods, over all seeds.

A check at small periods serves as a regression test. The theoretical
fixed-support bound in the accompanying note is far too large to run.
"""
from argparse import ArgumentParser
from math import gcd
from fractions import Fraction


def rad_divides(h, v):
    """Test rad(abs(h)) | v, without factoring. Require h nonzero, v positive."""
    h = abs(h)
    assert h and v > 0
    while h > 1:
        f = gcd(h, v)
        if f == 1:
            return False
        h //= f
    return True


def lane(x, m, n, q, R, T):
    """A state at modulus m with slope n/q. Return None if stride T fails."""
    assert 0 < q and gcd(n, q) == 1 and x > 0
    if T % q or n >= 6*q:
        return None
    h = q*x - m*n
    if h == 0:
        # At late translates the gcd is (m+k*T)/q, even when m == q.
        return n, 0, 1, True
    g = gcd(x, m)
    if T % (q*g) or not rad_divides(h//g, T//(q*g)):
        return None
    if g == 1:
        return x+m+R, n+q, q, False
    f = gcd(n, g)
    return x//g, n//f, q*(g//f), False


def cycle(R, T, j, C):
    """Start immediately after the putative reset at j modulo T."""
    x, n, q = C, 0, 1
    for m in range(j+1, j+T+1):
        output = lane(x, m, n, q, R, T)
        if output is None:
            return False
        x, n, q, reset = output
    return reset and x == C


def first_missing_prime(T):
    # The smallest missing prime can be found with trial division.
    p = 2
    while T % p == 0 or any(p % d == 0 for d in range(2, p) if d*d <= p):
        p += 1
    return p


def check_direct(R, T, j, C):
    """Independent check of a reported witness in six late periods."""
    x = C
    rows = []
    for k in range(1, 7):
        row = []
        for m in range(j+1+k*T, j+1+(k+1)*T):
            row.append(x)
            g = gcd(x, m)
            x = x//g if g > 1 else x+m+R
        assert x == C
        rows.append(row)
    for col in zip(*rows):
        assert all(a+c == 2*b for a,b,c in zip(col,col[1:],col[2:]))


def test_stride():
    # Compare exact criterion to full cycles of the bad-prime congruences.
    count = 0
    for T in range(1, 17):
        for m in range(1, 9):
            for x in range(1, 9):
                for a in range(2*T+1):
                    s = Fraction(a, T)
                    n, q = s.numerator, s.denominator
                    h = x*q - n*m
                    if not h:
                        continue
                    g = gcd(x, m)
                    # g = gcd(x,m) is necessary. A change at k=1 is enough
                    # if g does not divide both increments. Otherwise every
                    # extra prime divides h/g and recurs within abs(h/g).
                    direct = all(gcd(x+k*a, m+k*T) == g
                                 for k in range(1, abs(h)//g+1))
                    assert direct == (lane(x,m,n,q,4,T) is not None)
                    count += 1
    print(f"Stride comparisons passed: {count}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=128)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    test_stride()
    for R, T in [(0,2), (1,4), (2,4)]:
        found = [(j,C) for j in range(T) for C in range(1,6*gcd(T,j))
                 if cycle(R,T,j,C)]
        assert found, (R,T)
        for j,C in found:
            check_direct(R,T,j,C)
        print(f"Control R={R}, T={T}, (reset residue, constant) = {found}")
    tested = 0
    for T in range(1, args.through+1):
        for R in range(4, 6+first_missing_prime(T)):
            for j in range(T):
                for C in range(1,6*gcd(T,j)):
                    tested += 1
                    if cycle(R,T,j,C):
                        check_direct(R,T,j,C)
                        print("Candidate", R,T,j,C)
                        return
    print(f"No mixed cycle for R>=4, T=1..{args.through}. Starts tested: {tested}")


if __name__ == "__main__":
    main()
