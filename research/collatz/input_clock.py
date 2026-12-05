"""Finite, integer-only checks for InputClock.md. Run from any directory."""

from argparse import ArgumentParser
from math import comb

from count_crossings import weights


def ordinary(x):
    return 3 * x + 1 if x % 2 else x // 2


def residue_data(r, k):
    value, odd = r, 0
    for _ in range(k):
        if value % 2:
            odd += 1
            value = 3 * value + 1
        value //= 2
    return odd, value


def input_certificate(n, k):
    """Return ordinary time, endpoint, and the strict descent truth value."""
    if n < 2 or k < 0:
        raise ValueError("n must exceed one and k must be nonnegative")
    d = 1 << k
    q, r = divmod(n, d)
    p, s = residue_data(r, k)
    return k + p, s + 3**p * q, s - r < (d - 3**p) * q


def shell_parameters(length):
    """Largest k whose low-weight words all drop within length ordinary steps."""
    k, p, a = 0, 0, 1
    for candidate in range(1, length + 1):
        next_a, next_p = a, p
        while 2 * 3 * next_a <= 1 << candidate:
            next_a *= 3
            next_p += 1
        if candidate + next_p > length:
            break
        k, p, a = candidate, next_p, next_a
    return k, p


def true_misses(length):
    """Count starts missing the count, genuine table, and direct tests at t=length."""
    count_misses = witness_misses = direct_misses = 0
    for n in range(1 << length, 2 << length):
        x, a, b = n, 1, 1
        count_hit = witness_hit = direct_hit = False
        for t in range(length + 1):
            v, w = weights(x)
            count_hit |= v * a < w * b
            witness_hit |= v * x < w * n
            direct_hit |= x < n
            if direct_hit or t == length:
                break
            if x % 2:
                a *= 3
            else:
                b *= 2
            x = ordinary(x)
        assert not direct_hit or witness_hit
        assert not witness_hit or count_hit
        count_misses += not count_hit
        witness_misses += not witness_hit
        direct_misses += not direct_hit
    return count_misses, witness_misses, direct_misses


def double_deadline_lower(length):
    h = length - 6
    p, six = 0, 1
    while six < 1 << (2 * length):
        six *= 6
        p += 1
    if not (0 < p <= h and 3**p >= 1 << h):
        return 0
    return (comb(h, p) + h - 1) // h


def self_check():
    for k in range(1, 10):
        for r in range(1 << k):
            for q in (1, 2, 17):
                n = r + (q << k)
                time, end, drops = input_certificate(n, k)
                x = n
                for _ in range(time):
                    x = ordinary(x)
                assert (end, drops) == (x, x < n)
    r = 2_788_008_987
    x, p, e = r, 0, 0
    for _ in range(729):
        assert (1 << e) <= 3**p and x >= r
        if x % 2:
            p += 1
        else:
            e += 1
        x = ordinary(x)
    assert (p, e, x) == (282, 447, 2_710_690_535)
    assert 3**p < 1 << e
    record = 28_019_077_177_231_758_495
    x = record
    for _ in range(2456):
        assert x != 1
        x = ordinary(x)
    assert x == 1
    assert double_deadline_lower(128) == 7_716_297_623_879_595_069_033


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--shells", type=int, nargs="+", default=[])
    parser.add_argument("--certificate", type=int, nargs=2, metavar=("N", "K"))
    args = parser.parse_args()
    self_check()
    if args.certificate:
        print("ordinary time, endpoint, strict descent:", input_certificate(*args.certificate))
    if args.shells:
        print("L    K    P    count misses    table misses    direct misses    upper bound")
    for length in args.shells:
        if length < 1:
            parser.error("shell lengths must be positive")
        k, p = shell_parameters(length)
        upper = (1 << (length - k)) * sum(comb(k, j) for j in range(p + 1, k + 1))
        counts = true_misses(length)
        assert counts[2] <= upper
        print(length, k, p, *counts, upper)
