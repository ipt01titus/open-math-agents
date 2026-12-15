"""Independent check of each reported infinite progression.
The input is the output of classes.cpp. Enumerate the full divisor g of z.
"""
import sys
from math import gcd
from functools import lru_cache

P = 255255
K = 50
Z = 6*K+41
divs = [[g for g in range(1, z+1) if z % g == 0] for z in range(Z+1)]


@lru_cache(maxsize=None)
def edges(j, M, D, z, s):
    if z > 6*j+41:
        return ()
    out = []
    x = (z+s) % 2
    for g in divs[z]:
        if gcd(g, P) != gcd(D, z):
            continue
        h = g & -g
        if M % h or (h > 1) != (M > 1 and x == 0):
            continue
        if g == 1:
            out.append((z+j, 1-s))
        elif h == 1:
            out.append((z//g, s))
        else:
            out.append((z//g, 1-(z//g)%2))
            if M == h:
                out.append((z//g, (z//g)%2))
    return out


def check(r, C):
    assert 0 <= r < 2*P and abs(C) <= 32 and C % 3 and (r+C) % 2
    values = {(z, b) for z in range(1, Z+1) for b in (0, 1)}
    for j in range(K, 0, -1):
        m = C-3*j
        M, D = m & -m, gcd(P, r+j)
        values = {v for z, s in values for v in edges(j, M, D, z, s)}
        if not values:
            return
    raise AssertionError((r, C, len(values)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    covered = set()
    for line in sys.stdin:
        r, C = map(int, line.split())
        assert r not in covered
        check(r, C)
        covered.add(r)
    assert 3440 in covered
    print("verified classes", len(covered), "modulo", 2*P)
