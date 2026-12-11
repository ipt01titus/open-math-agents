"""Verify a partial Collatz rank induction with Python 3 (no dependencies).

T(n) is n/2 for even n and (3n+1)/2 for odd n. On starts coprime to 3
multiply the earlier predecessor rank by a positive integer depending
on n mod 3456. The verifier compares the baseline (207 unresolved
classes modulo 27648) against this rank (175, all previously unresolved).
All 32 newly covered classes use i <= 14 forward steps and j <= 16
comparison steps. The base cases 1 and 2 reach 1 directly.

A certificate for n gives a start m of smaller weighted
rank whose trajectory meets that of n. A hypothetical nonconvergent
start of minimum weighted rank must belong to one of the returned
exceptional classes. Multiples of 3 reach a unit: halve until odd and
take one odd step. The finite computations do not prove convergence
in the remaining classes or descent in the earlier unweighted rank.
"""
from functools import lru_cache
from math import gcd

Q = 27648
PERIOD = 3456
WEIGHTS = (0, 11, 6, 0, 12, 13, 0, 12, 12)
# Each row groups residues having the indicated multiplier.
GROUPS = {103: [199,
       395,
       487,
       551,
       667,
       719,
       911,
       991,
       1135,
       1259,
       1351,
       1451,
       1529,
       1639,
       1721,
       1799,
       1819,
       1883,
       2063,
       2143,
       2153,
       2231,
       2287,
       2503,
       2603,
       2791,
       2855,
       2873,
       2971,
       3035,
       3041,
       3295,
       3305,
       3439],
 106: [521, 1385, 3113],
 109: [137, 379, 1145, 1531, 2683, 3449],
 112: [299, 569, 731, 1001, 1703, 2681, 3215],
 115: [530, 1043, 1745, 2258, 2771],
 118: [2297],
 120: [206, 638, 1502, 2366],
 121: [1394, 1907],
 127: [2411],
 132: [1934],
 136: [827, 854, 1097, 1367, 2177, 3230],
 142: [1718, 3446]}


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def classify(factors):
    # Rank is three times the old predecessor rank times its multiplier.
    # Depending on r, it has form a*(2*n) or a*(2*n-1).
    def coefficients(r):
        if r % 3 == 0:
            return 0, 0
        multiplier = factors.get(r, 100)
        if r % 9 in (2, 8):
            return 0, multiplier * WEIGHTS[((2*r-1)//3) % 9]
        return 3 * multiplier * WEIGHTS[(2*r) % 9], 0

    table = [coefficients(r) for r in range(PERIOD)]

    def rank(n):
        even, odd = table[n % PERIOD]
        return even * (2*n) + odd * (2*n-1)

    @lru_cache(None)
    def maxima(divisor, residue):
        entries = table[residue::divisor]
        return max(x for x, _ in entries), max(y for _, y in entries)

    def has_witness(start, increment, endpoint, stride):
        initial = rank(start)
        growth = rank(start+increment) - initial
        stack = [(endpoint, stride, 0)]
        while stack:
            m, s, depth = stack.pop()
            if s % 3 == 0:
                if m % 3 == 0:
                    # Only doubling is legal along this entire backward tree.
                    continue
                divisor = gcd(s, PERIOD)
                ae, ao = maxima(divisor, m % divisor)
                # Compare intercept and slope for all start+increment*t.
                # Every residue reached by m+s*t is in the slice above.
                if (max(ae*2*m, ao*(2*m-1)) < initial
                        and 2*s*max(ae, ao) <= growth):
                    return True
            if depth < 16:
                stack.append((2*m, 2*s, depth+1))
                if m % 3 == 2 and s % 3 == 0:
                    stack.append(((2*m-1)//3, 2*s//3, depth+1))
        return False

    def covered(start, increment, endpoint, stride, depth):
        if has_witness(start, increment, endpoint, stride):
            return True
        if depth == 14:
            return False
        # Split an affine family by parameter parity exactly when its next
        # forward step would otherwise depend on the parameter.
        parts = 1 if stride % 2 == 0 else 2
        for bit in range(parts):
            y = endpoint + bit*stride
            next_stride = stride*parts*(3 if y % 2 else 1)//2
            if not covered(start+bit*increment, parts*increment,
                           step(y), next_stride, depth+1):
                return False
        return True

    missing = set()
    for r in range(1, Q):
        first = r if r > 2 else r+Q
        if r % 3 and not covered(first, Q, first, Q, 0):
            missing.add(r)

    # Prior variable-length certificate for r=9215. Put a=v2(n+1),
    # A=3^a*(n+1)/2^a. T^a(n)=A-1. If A=1 mod 4, m=3(n+1)/4-1
    # reaches (A-1)/4 at time a, where n arrives at time a+2.
    # Indeed T^(a-2)(m)=A/3-1, which is 2 mod 4; halve then take an
    # odd step. If A=3 mod 4, take m=2n+1: T^(a+1)(m)=3A-1.
    # Two more halvings meet T^(a+2)(n)=(3A-1)/4. Check the modified
    # rank inequalities at the first start and check their slopes.
    r = 9215
    for candidate in (lambda n: 3*(n+1)//4-1, lambda n: 2*n+1):
        m, next_m = candidate(r), candidate(r+Q)
        assert (next_m-m) % PERIOD == 0
        assert rank(m) < rank(r)
        assert rank(next_m)-rank(m) <= rank(r+Q)-rank(r)
    missing.discard(r)
    return missing


if __name__ == "__main__":
    factors = {r: a for a, residues in GROUPS.items() for r in residues}
    previous, current = classify({}), classify(factors)
    assert len(previous) == 207 and all(r % 27 == 17 for r in previous)
    assert current < previous and len(current) == 175
    print("Newly certified residues modulo", Q, ":", sorted(previous-current))
    print("Remaining residues modulo", Q, ":", sorted(current))
