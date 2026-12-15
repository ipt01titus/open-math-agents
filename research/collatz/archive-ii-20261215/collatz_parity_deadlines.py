"""Verify finite meeting deadlines on the indicated residue classes. Run with Python 3."""
from collections import Counter

from collatz_meeting_window import F, PERIOD, classify

def unresolved_prefixes():
    histogram = Counter()
    for residue in (7, 15, 27, 31):
        for n in range(residue, PERIOD, 32):
            if n % 3 == 2:
                continue
            start = n if n >= 1000 else n + PERIOD
            if classify(start)[0] is not None:
                continue
            x, odd = start, 0
            for _ in range(F):
                odd += x % 2
                x = (3*x+1)//2 if x % 2 else x//2
            histogram[odd] += 1
    return histogram

def advance(counts, time):
    # A surviving word with p odd steps must satisfy
    # (3001/1000)**p >= 2**time, since every pre-descent state is >=1000.
    next_counts = Counter()
    for odd, count in counts.items():
        for p in (odd, odd + 1):
            if 3001**p >= (2**time) * 1000**p:
                next_counts[p] += count
    return next_counts

if __name__ == '__main__':
    from fractions import Fraction
    counts = unresolved_prefixes()
    assert counts == {8:15366, 9:24822, 10:14972, 11:3940, 12:394}
    worst = {12: 1}
    for t in range(13, 361):
        counts = advance(counts, t)
        worst = advance(worst, t)
        if t in (129, 184, 241, 360):
            suffixes = 2**(t-F)
            print(t, 'certified fractions (worst unresolved class, all eligible classes):',
                  1-Fraction(sum(worst.values()), suffixes),
                  1-Fraction(sum(counts.values()), 248832*suffixes))
