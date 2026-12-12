"""Finite signed-projection tests for offsets 4 through 15.
Python 3.9 or later. No floating point, sampling or external packages.
"""
from fractions import Fraction
from math import gcd, lcm

GOAL = lcm(*range(1, 129))
CAP = 85000


def require(cond):
    if not cond:
        raise ArithmeticError("failed certificate")


def central_values(R):
    # At -40 the incoming value is greater than -6(41-R)-36
    # and at most 6(40+4) by discount from a preceding reset.
    possible = set(range(-6*(41-R)-36, 265))
    for i in range(-40, 0):
        # A reset at i can return at most 6*abs(i).
        after = set(range(1, 6*abs(i)+1))
        for y in possible:
            g = gcd(i, y)
            after.add(y//g if g > 1 else y+i+R)
        possible = after
    return possible


def first_options(R, seed):
    # Follow the full period projection until enough ordinary
    # divisors occur. Retain all possible earlier reset slopes.
    y, A, D, used = seed, 0, 1, 1
    slopes, early = set(), set()
    for i in range(1, CAP+1):
        # Incoming slope at i equals (s1+A)/D.
        z = D*y - i*A
        if 0 <= z < 6*i:
            s = Fraction(z, i)
            slopes.add(s)
            if i < 128:
                early.add(s)
        g = gcd(i, y)
        used = lcm(used, g)
        if g == 1:
            y += i+R
            A += D
        else:
            y //= g
            D *= g
        if used % GOAL == 0 and i >= 128:
            return slopes, early, i
    raise ArithmeticError("ordinary prefix too short")


def replay(R, seed, s):
    # Incoming slope is a/b, with no reduction needed at ordinary steps.
    # An aligned positive input must perform a proportional reset.
    a, b = s.numerator, s.denominator
    y, used, q129 = seed, 1, None
    for i in range(1, CAP+1):
        if i*a == y*b:
            y = a//gcd(a, b)
            a, b = 0, 1
        else:
            g = gcd(i, y)
            used = lcm(used, g)
            if g == 1:
                y += i+R
                a += b
            else:
                y //= g
                b *= g
        if i == 128:
            q129 = b//gcd(a, b)
        if i >= 128 and used % GOAL == 0:
            return i, q129
    raise ArithmeticError("replay too short")


def main():
    smallest = None
    total, short = 0, 0
    for R in range(4, 16):
        if R <= 7:
            a = central_values(R)
            require(1 <= min(a) and max(a) <= 128)
            print(f"R={R} signed center interval {min(a)}..{max(a)}")
        for seed in [1, R+1]:
            slopes, early, latest = first_options(R, seed)
            for s in slopes:
                stop, q = replay(R, seed, s)
                latest = max(latest, stop)
                if s in early:
                    require(q % 2 == 0 and q > 2**70)
                    smallest = q if smallest is None else min(smallest, q)
            total += len(slopes)
            short += len(early)
            print(f"R={R} seed={seed} candidates={len(slopes)} "
                  f"early={len(early)} last required step={latest}")
    print(f"Distinct slopes per seed, summed: {total}. Early: {short}.")
    print(f"Smallest early-path q at 129: {smallest}. All even and >2^70.")


if __name__ == "__main__":
    main()
