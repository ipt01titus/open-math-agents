"""Exact waiting times in ordinary Collatz time. Run without Python -O."""

import argparse
import csv
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

from count_crossings import EVEN_ROWS, weights
from growing_sieve import survives


def first_crossing(n):
    """Return time, p, e, y, and the source of the first weighted crossing."""
    y = n
    p = e = 0
    while True:
        a, b = weights(y)
        if a * 3**p < b * 2**e:
            return p+e, p, e, y, (a*y)//b
        if y % 2:
            y = 3*y + 1
            p += 1
        else:
            y //= 2
            e += 1


@lru_cache(None)
def hits(t, p, a, b):
    return a * 3**p < (b << (t-p))


def advance(t, states):
    """Advance the still-waiting residue classes by one ordinary step."""
    next_states = defaultdict(int)
    for (p, residue, forced_even), count in states.items():
        half = (5*residue) % 9
        if not hits(t,p,*EVEN_ROWS[half]):
            next_states[p,half,False] += (2 if forced_even else 1)*count
        if not forced_even and not hits(t,p,1,1):
            next_states[p+1,(3*residue+1)%9,True] += count
    return next_states


def tail_densities(deadline):
    """Natural densities of starts without a crossing through t, inclusive."""
    states = {(0,r,False): 1 for r in range(9)}
    denominator = 9
    tail = []
    for t in range(deadline+1):
        states = advance(t,states)
        denominator *= 2
        tail.append(Fraction(sum(states.values()), denominator))
    return tail


def worst_prefix_tails(observed, deadline):
    """Maximum conditional tail over separate parity/residue histories."""
    states = {(0,r,False): 1 for r in range(9)}
    for t in range(observed+1):
        states = advance(t,states)
    maximal_odd = {}
    for p,r,forced in states:
        start = observed+1
        if forced:
            r = (5*r) % 9
            if hits(start,p,*EVEN_ROWS[r]):
                continue
            start += 1
        # For identical (time, residue), a bigger initial slope can only
        # postpone a crossing for a given continuation of the parity word.
        key = (start,r)
        maximal_odd[key] = max(p, maximal_odd.get(key,-1))
    tails = [Fraction(0)]*(deadline+1)
    for (start,r),p in maximal_odd.items():
        states = {(p,r,False): 1}
        for t in range(start,deadline+1):
            states = advance(t,states)
            tail = Fraction(sum(states.values()),1 << (t-start+1))
            tails[t] = max(tails[t],tail)
    # Values before observed+2 are outside this bound (some histories are
    # still in the middle of the final odd/halving pair).
    return tails[observed+2:], maximal_odd


def brute_tail(deadline):
    """Independent residue enumeration for short deadlines, using actual integers."""
    period = 9 << (deadline+1)
    remaining = [0]*(deadline+1)
    for n in range(1,period+1):
        y, numerator, denominator = n, 1, 1
        for t in range(deadline+1):
            a, b = weights(y)
            if a*numerator < b*denominator:
                break
            remaining[t] += 1
            if y % 2:
                y = 3*y+1
                numerator *= 3
            else:
                y //= 2
                denominator *= 2
    return [Fraction(count,period) for count in remaining]


def exact_fall_clock(k):
    """Extra halvings in the constructed rise-then-fall family, for k>=3."""
    # The state at ordinary time 2k is -1 mod 9 and remains even until
    # after the predicted crossing. Five is the inverse of two modulo nine.
    residue = 8
    for j in range(k+1):
        half = (5*residue) % 9
        a, b = EVEN_ROWS[half]
        if a * 3**k < b << (k+j):
            return j
        residue = half
    raise AssertionError("a contracting row must occur by j=k")


def certificate_family(k):
    """A positive arithmetic progression with assigned first clock 2k+j."""
    j = exact_fall_clock(k)
    modulus = 3 << (j+1)
    # q=1 mod 3 and 3^k*q=1 mod 2^(j+1); choose q large enough for a real witness.
    q = pow(3, -k, 1 << (j+1))
    stride = 1 << (j+1)
    while q % 3 != 1:
        q += stride
    threshold = 9 << j
    q += max(0, (threshold-q+modulus-1)//modulus)*modulus
    return (q << k)-1, modulus << k, 2*k+j


def make_residual_table(path):
    rows = []
    for n in range(2,1_000_001):
        if survives(n,64):
            time, p, e, y, src = first_crossing(n)
            assert src < n
            rows.append((n,time,time-129,p,e,y,src))
    assert len(rows)==314 and max(row[1] for row in rows)==284
    if path:
        with open(path, "w", newline="") as output:
            writer = csv.writer(output, lineterminator="\n")
            writer.writerow(("start","first_time","steps_after_129","odd_steps",
                             "halvings","meeting_value","smaller_source"))
            writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", help="write the 314 individual deadlines to this file")
    args = parser.parse_args()
    tails = tail_densities(675)
    assert tails[:13] == brute_tail(12)
    assert tails[129] == Fraction(210897094560302907371,604462909807314587353088)
    for denominator, expected in [(2,152),(10,209),(100,296),(1000,387),(10000,481),(100000,577),(1000000,675)]:
        cutoff = next(t for t in range(129,len(tails)) if denominator*tails[t] <= tails[129])
        assert cutoff == expected
        print(f"At most 1/{denominator} of the time-129 survivors still waiting at t={cutoff}")
    conditional, maximum = worst_prefix_tails(129,889)
    assert len(maximum)==8
    for denominator, expected in [(2,393),(10,517),(100,651),(1000,773),(10000,889)]:
        cutoff = 131 + next(i for i,tail in enumerate(conditional) if denominator*tail<=1)
        assert cutoff == expected
        print(f"Every surviving prefix: at most 1/{denominator} still waiting at t={cutoff}")
    for k in (3,4,10,20,50,100,1000):
        n, stride, expected = certificate_family(k)
        for i in range(3):
            start = n+stride*i
            time, _, _, _, source = first_crossing(start)
            assert time == expected and source < start
        print(f"k={k}: first ordinary time {expected}")
    for n, expected in [(667375,284),(63728127,612),(2788008987,720)]:
        time, p, e, y, source = first_crossing(n)
        assert time == expected and source < n
        print(n, time, p, e, y, source)
    make_residual_table(args.csv)


if __name__ == "__main__":
    main()
