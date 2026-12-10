#!/usr/bin/env python3
"""Exact period-cap obstruction in the signed affine model of OEIS A262922."""
import argparse
import json
from fractions import Fraction
from math import gcd


def insist(prop, msg):
    if not prop:
        raise ArithmeticError(msg)


def replay(R, m, b, p, q, Q):
    """Follow a reduced, fully known state, including every proportional reset."""
    for index in range(m, m+60000):
        if q > Q or p > 6*q or (p == 0 and b <= 0):
            return index
        if b*q == index*p:
            b, p, q = p, 0, 1
        else:
            g = gcd(b, index)
            if g == 1:
                b += index+R
                p += q
            else:
                b //= g
                h = gcd(p, g)
                p //= h
                q *= g//h
    raise ArithmeticError(f"unresolved continuation at offset {R}")


def verify_seed(R, v, Q, stats):
    b, A, U = v, 1, 0
    threshold = 6*Q*Q
    for m in range(1, 60001):
        if A > threshold:
            midpoint = Fraction(2*U+6, 2*A)
            x = midpoint.limit_denominator(Q)
            if U*x.denominator <= A*x.numerator <= (U+6)*x.denominator:
                end = replay(R, m, b, x.numerator, x.denominator, Q)
                stats['narrow_continuations'] += 1
                stats['last_replay'] = max(stats['last_replay'], end)
            stats['last_prefix'] = max(stats['last_prefix'], m)
            return
        if b > 0 and m*U <= b*A <= m*(U+6):
            g = gcd(b, m)
            end = replay(R, m+1, b//g, 0, 1, Q)
            stats['first_resets'] += 1
            stats['last_first_reset'] = max(stats['last_first_reset'], m)
            stats['last_replay'] = max(stats['last_replay'], end)
        g = gcd(b, m)
        if g == 1:
            b += m+R
            U += A
        else:
            b //= g
            A *= g
    raise ArithmeticError(f"unresolved ordinary prefix at offset {R}, seed {v}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--digits', type=int, default=1000)
    ap.add_argument('--first', type=int, default=4)
    ap.add_argument('--last', type=int)
    args = ap.parse_args()
    insist(1 <= args.digits <= 1000 and args.first >= 4, 'invalid inputs')
    Q = 10**args.digits
    maxR = (24576*Q).bit_length()-1
    last = maxR if args.last is None else min(args.last, maxR)
    stats = dict(offsets=0, seeds=0, first_resets=0, last_first_reset=0,
                 narrow_continuations=0, last_prefix=0, last_replay=0)
    for R in range(args.first, last+1):
        for v in ((-1, 1, R-1, R+1) if R < 12 else (1,)):
            verify_seed(R, v, Q, stats)
            stats['seeds'] += 1
        stats['offsets'] += 1
    print(json.dumps(dict(digits=args.digits, first=args.first, last=last, maxR=maxR, **stats), sort_keys=True))


if __name__ == '__main__':
    main()
