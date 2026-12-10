#!/usr/bin/env python3
"""Independent Farey-neighbor and exact rational trajectory checks."""
import argparse
import json
from fractions import Fraction
from math import gcd


def require(ok):
    if not ok:
        raise ArithmeticError("certificate validation failed")


def neighbors(n, d, Q):
    """Return an exact midpoint or both adjacent fractions of order Q."""
    x, y = n, d
    a, b, c, e = 0, 1, 1, 0
    while y:
        t, r = divmod(x, y)
        if b+t*e > Q:
            k = (Q-b)//e
            f, h = a+k*c, b+k*e
            left, right = (f, h), (c, e)
            if f*e > c*h:
                left, right = right, left
            u, v = left
            w, z = right
            require(v*w-u*z == 1 and v+z > Q and 0 < v <= Q and 0 < z <= Q)
            require(u*d < n*v and n*z < w*d)
            return [left, right]
        a, b, c, e = c, e, a+t*c, b+t*e
        x, y = y, r
    require(c*d == n*e and 0 < e <= Q and gcd(c, e) == 1)
    return [(c, e)]


def follow(R, b, x, start, Q):
    for m in range(start, start+80000):
        if x.denominator > Q or x > 6 or (x == 0 and b <= 0):
            return m
        if x*m == b:
            b, x = x.numerator, Fraction(0)
        else:
            g = gcd(m, b)
            if g > 1:
                b //= g
                x /= g
            else:
                b += m+R
                x += 1
    raise ArithmeticError((R, start))


def check(Q):
    last = (24576*Q).bit_length()-1
    info = dict(offsets=0, seeds=0, first_resets=0, prefix_candidates=0, last_replay=0, last_prefix=0)
    cutoff = 12*Q*Q
    for R in range(4, last+1):
        seen = set()

        def continuation(m, b, x):
            key = (m, b, x)
            if key not in seen:
                seen.add(key)
                info['last_replay'] = max(info['last_replay'], follow(R, b, x, m, Q))

        for v in ([-1, 1, R-1, R+1] if R < 12 else [1]):
            b, product, weighted = v, 1, 0
            a, width = (1, 6) if R < 12 else (R-7, 1)
            info['seeds'] += 1
            for m in range(1, 80001):
                if product > cutoff:
                    lo = a*weighted
                    hi, den = lo+width, a*product
                    require((hi-lo)*Q*Q < den)
                    for p, q in neighbors(lo+hi, 2*den, Q):
                        if lo*q <= p*den <= hi*q:
                            continuation(m, b, Fraction(p, q))
                            info['prefix_candidates'] += 1
                    info['last_prefix'] = max(info['last_prefix'], m)
                    break
                diff = product*b-m*weighted
                if b > 0 and 0 <= diff and a*diff <= width*m:
                    y = Fraction(b, m)
                    continuation(m+1, y.numerator, Fraction(0))
                    info['first_resets'] += 1
                g = gcd(m, b)
                if g == 1:
                    weighted += product
                    b += R+m
                else:
                    product *= g
                    b //= g
            else:
                raise ArithmeticError("ordinary path did not narrow")
        info['offsets'] += 1
    return dict(last_offset=last, **info)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--digits', type=int, default=1000)
    digits = ap.parse_args().digits
    require(1 <= digits <= 1000)
    print(json.dumps(check(10**digits), sort_keys=True))
