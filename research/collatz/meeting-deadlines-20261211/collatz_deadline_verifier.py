"""Finite deadlines for predecessor-rank descent on n = 17 mod 27.

Run with Python 3.8+. T is the shortcut Collatz map. A witness is a
positive m coprime to 3 with rank(m) < rank(n) and T^i(n) = T^j(m).
This file checks i <= 11 and j <= 16 for 20 additional parent classes,
and proves that for each of the other 207 and every finite F there are
arbitrarily large starts with no witness satisfying i <= F and j <= 16.
It gives no conclusion about unbounded clocks or global convergence.
"""
from math import gcd

Q = 27 * 2**10
WEIGHTS = (0, 11, 6, 0, 12, 13, 0, 12, 12)


def rank(y):
    """Minimum weighted rank of a positive, 3-coprime predecessor of y."""
    even = 2 * y
    best = even * WEIGHTS[even % 9]
    odd, remainder = divmod(2 * y - 1, 3)
    if remainder == 0 and odd % 3:
        best = min(best, odd * WEIGHTS[odd % 9])
    return best


def lower_rank(n, m, stride, modulus):
    # The candidate is m + stride*t. On each fixed residue modulo 27
    # its rank is affine: whenever an odd predecessor is legal it wins,
    # since 13*(2*y-1)/3 < 6*2*y. The start's residue is fixed too.
    if m % 3 == 0 or stride % 3:
        return False
    period = 27 // gcd(stride, 27)
    for t in range(period):
        start = n + modulus * t
        candidate = m + stride * t
        gap = rank(start) - rank(candidate)
        next_gap = rank(start + period * modulus) - rank(candidate + period * stride)
        if gap <= 0 or next_gap < gap:
            return False
    return True


def inverse_search(n, endpoint, stride, modulus):
    # Each entry represents a valid inverse word for the whole class.
    stack = [(endpoint, stride, 0)]
    while stack:
        m, step, depth = stack.pop()
        if lower_rank(n, m, step, modulus):
            return True
        if depth < 16:
            stack.append((2 * m, 2 * step, depth + 1))
            if m % 3 == 2 and step % 3 == 0:
                stack.append(((2 * m - 1) // 3, 2 * step // 3, depth + 1))
    return False


def certified(n, modulus=Q, horizon=10):
    value, stride = n, modulus
    for i in range(horizon + 1):
        if inverse_search(n, value, stride, modulus):
            return True
        if i < horizon:
            assert stride % 2 == 0
            if value % 2:
                value, stride = (3 * value + 1) // 2, 3 * stride // 2
            else:
                value, stride = value // 2, stride // 2
    return False


REVERSE = 16
PREFIX = 10
CUTOFF = PREFIX + REVERSE + 18
TERNARY = 3 ** (REVERSE + 3)


def shortcut(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def odd_tail_residue(r):
    # T^10(r + 1024*t) = value + odd_slope*t. Force its next
    # CUTOFF-10 steps to be odd by making it -1 modulo 2^(CUTOFF-10).
    value, odd_slope = r, 1
    for _ in range(PREFIX):
        if value % 2:
            odd_slope *= 3
        value = shortcut(value)
    modulus = 2 ** (CUTOFF - PREFIX)
    t = (-1 - value) * pow(odd_slope, -1, modulus) % modulus
    return r + 2**PREFIX * t


def excludes_early_witnesses(r, lift):
    # Combine the dyadic prefix with the ternary residue r + 27*lift.
    dyadic = 2**CUTOFF
    seed = odd_tail_residue(r)
    seed += dyadic * ((r + 27*lift - seed) * pow(dyadic, -1, TERNARY) % TERNARY)
    modulus = dyadic * TERNARY
    assert seed % Q == r
    base_rank = rank(seed)
    rank_stride = rank(seed + modulus) - base_rank
    endpoint, stride = seed, modulus
    for i in range(CUTOFF):
        # Exhaust every inverse word for this endpoint. At depth <= 16,
        # the stride remains divisible by 27. Thus legality is constant
        # and rank is affine across the entire progression.
        stack = [(endpoint, stride, 0)]
        while stack:
            m, step, depth = stack.pop()
            assert step % 27 == 0
            if m % 3 and (rank(m) < base_rank or rank(m + step) - rank(m) < rank_stride):
                return False
            if depth < REVERSE:
                stack.append((2*m, 2*step, depth+1))
                if m % 3 == 2:
                    stack.append(((2*m-1)//3, 2*step//3, depth+1))
        if i >= PREFIX:
            assert endpoint % 2
        stride = (3*stride if endpoint % 2 else stride) // 2
        endpoint = shortcut(endpoint)
    return True


# Why this finite check excludes arbitrary fixed forward deadlines:
# For any F >= CUTOFF, extend the odd tail through F by imposing more
# binary digits in odd_tail_residue. The slope there is odd, so each
# extension exists and agrees with the old one. Keep the ternary
# residue unchanged by the Chinese remainder theorem. There are
# arbitrarily large positive integers in the resulting progression.
# The finite test excludes witnesses for i < CUTOFF on its parent.
# For CUTOFF <= i <= F write y=T^i(n). Since T(x)+1 >= (x+1)/2
# and an odd step multiplies x+1 by 3/2, we have
# y+1 >= (3/2)^(i-10) * (n+1)/1024. Any reverse step takes y to
# an x with x+1 >= (2/3)*(y+1). For j <= 16, this gives m+1 >=
# (3/2)^18 * (n+1)/1024 > n+1. Finally rank(m) >= 4*m-2 for
# every unit, with equality at n = 17 mod 27. Hence rank(m)>rank(n).
# For smaller F the same conclusion follows from F=CUTOFF.


def descends_at_eleven(n):
    modulus = 2 * Q
    value, stride = n, modulus
    for _ in range(11):
        stride = (3 * stride if value % 2 else stride) // 2
        value = shortcut(value)
    return lower_rank(n, value, stride, modulus) and value < n and stride <= modulus


if __name__ == "__main__":
    missing = [r for r in range(17, Q, 27) if not certified(r)]
    closed, obstructed = [], []
    for r in missing:
        if all(descends_at_eleven(n) for n in (r, r+Q)):
            closed.append(r)
        elif any(excludes_early_witnesses(r, lift) for lift in range(3)):
            obstructed.append(r)
        else:
            raise AssertionError(f"Unclassified parent {r}")
    assert (len(missing), len(closed), len(obstructed)) == (227, 20, 207)
    print("Newly certified residues modulo", Q, "are", closed)
    print("Residues with a fixed-deadline obstruction:", len(obstructed))
