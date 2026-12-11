"""Exact early-meeting sieve for N(t)=27648*t-10. Standard-library Python.

Give a positive t as a decimal argument to test it after building the sieve.
Use the shortcut Collatz operation. Assume 2^34 divides X=19683*t-4,
and let a=v2(X). A positive answer gives a meeting T^i(N(t))=T^j(N(u))
with 1<=u<t, i<34 and j<=34. A negative answer excludes all such meetings
at comparison cap 34 through i=10+a+floor((a-24)*log2(3/2)).

A separate positive result applies without the binary condition. If
s=v3(8192*t-3)>=55, N(t) itself is reached from a smaller N(u) in at
most s+60 steps. To see this, reverse two odd steps, one even step,
then s odd steps. The shifted value just before the last s inverses
is D=8*(N(t)+1)/9-1=3*(8192*t-3). Thus these inverses are legal and
their endpoint y=(2/3)^s*D-1 is a positive unit modulo 3 with
y < (8/9)*(2/3)^s*N(t). The ancestor_cost lemma of the preceding
collatz_parameter_deadlines.py gives some N(u)<2^32*y meeting y at
clocks j<=57 from N(u) and i<=8 from y. The latter clock lies on
the known length-(s+3) path from y to N(t), so extend the former
path by s+3-i steps. Because 2^32*(8/9)*(2/3)^55<1, u<t.
One may also take just 55 final odd inverses for every t in this
progression, yielding a uniform 115-step comparison bound.

The source after ten steps is X-1. From there it takes a odd steps,
each multiplying the shifted value (x+1) by 3/2. At source times
34..10+a this is at least (3/2)^24 X. Every comparison endpoint shifted
by one is strictly below that bound, by the prefix table and j<=34.
Each subsequent step multiplies the shifted value by at least 1/2,
which gives the stated additional exclusion interval.

The finite computation below handles all source times 0..33. Comparison
times below ten use the prefix directly. For times 10..34 reverse up to
24 steps to find the required value 19683*u-5. A final integral inverse
value guarantees integrality at every intermediate step: an uncancelled
denominator divisible by 3 persists through both inverse formulas. Each
integral inverse of a positive integer is positive and has the required
parity. The comparisons below therefore detect genuine trajectory meetings.
"""
from collections import defaultdict
from fractions import Fraction
from math import gcd
import argparse

M = 19683
B = 2**34
OFFSET = 4 * pow(M, -1, B) % B
PREFIX = [(27648, -10), (13824, -5), (20736, -7), (31104, -10),
          (15552, -5), (23328, -7), (34992, -10), (17496, -5),
          (26244, -7), (39366, -10), (M, -5)]


def source(i):
    if i < 10:
        return PREFIX[i]
    multiplier = Fraction(3, 2)**(i-10)
    return M*multiplier, -4*multiplier-1


def check_bounds():
    # A recovered parameter has the form slope*t+intercept. Verify a
    # uniform bound on |intercept/(slope-1)| for every unequal slope.
    # An inverse odd step subtracts 1/3, and no inverse slope exceeds 2.
    worst = Fraction(0)
    targets = [(q, c, 0) for q, c in PREFIX[:10]]
    targets.extend((M, -5, k) for k in range(25))
    for i in range(34):
        p, c = source(i)
        for q, constant, k in targets:
            for h in range(k+1):
                scale = Fraction(2**k, 3**h)
                slope = scale*p/q
                error = (scale*abs(c) + Fraction(2**k-1, 3) + abs(constant))/q
                if slope != 1:
                    worst = max(worst, error/abs(slope-1))
    assert worst < 21110 < B//M
    # X is a positive multiple of B, so every eligible t exceeds B/M.


def build_sieve():
    hits = set()

    def compare(A, C, D, q, constant):
        # t=OFFSET+B*s and reverse endpoint=(A*s+C)/D=q*u+constant.
        difference = A-D*q*B
        if difference > 0 or (difference == 0 and C-D*constant >= D*q*OFFSET):
            return
        modulus = D*q
        divisor = gcd(A, modulus)
        target = D*constant-C
        if target % divisor:
            return
        modulus //= divisor
        assert modulus % 2 == 1
        s = target//divisor * pow(A//divisor, -1, modulus) % modulus
        hits.add((modulus, (OFFSET+B*s) % modulus))

    def visit(A, C, D, remaining):
        compare(A, C, D, M, -5)
        # Even choosing the smallest inverse slope at each remaining step
        # would give a parameter slope greater than one.
        if not remaining or A*2**remaining > M*B*D*3**remaining:
            return
        visit(2*A, 2*C, D, remaining-1)
        if (2*C-D) % gcd(2*A, 3*D) == 0:
            visit(2*A, 2*C-D, 3*D, remaining-1)

    for i in range(34):
        p, c = source(i)
        A, C = p*B, p*OFFSET+c
        assert int(A) == A and int(C) == C
        A, C = int(A), int(C)
        for q, constant in PREFIX[:10]:
            compare(A, C, 1, q, constant)
        visit(A, C, 1, 24)

    disjoint = defaultdict(set)
    for modulus, residue in sorted(hits):
        if any(residue % q in rows for q, rows in disjoint.items() if q < modulus):
            continue
        disjoint[modulus].add(residue)
    return disjoint


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('t', type=int, nargs='?')
    args = parser.parse_args()
    check_bounds()
    rows = build_sieve()
    assert sum(map(len, rows.values())) == 285959
    assert max(rows) == 3**29 and rows[3**29] == {18195749069091}
    for r in range(9):
        share = sum((Fraction(9, max(9, q))
                     for q, residues in rows.items() for x in residues
                     if (x-r) % min(9, q) == 0), Fraction(0))
        print(f't mod 9 = {r}: {share} ({100*float(share):.8f}% early)')
    if args.t is not None:
        X = M*args.t-4
        if args.t <= 0 or X % B:
            parser.error('t must be positive with 2^34 dividing 19683*t-4')
        if any(args.t % q in residues for q, residues in rows.items()):
            print('Meeting with a smaller parameter by forward time 33.')
        else:
            a = (X & -X).bit_length()-1
            r = a-24
            extra = (3**r).bit_length()-1-r
            print('No meeting with comparison cap 34 through forward time', 10+a+extra)


if __name__ == '__main__':
    main()
