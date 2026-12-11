"""Finite partial result for the Collatz conjecture. Run with Python 3.

For each residue r coprime to 3 modulo Q, seek one pair of paths valid
for every n = r + Q*t, n > 2. A certificate consists of i forward
shortcut steps from n and j inverse steps from that endpoint to m,
with S(m) < S(n). Thus the trajectories meet. If every smaller-ranked
positive start coprime to 3 converges, the certificate implies that n
converges. The missing classes prevent closing this induction.
"""
from collections import Counter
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


def lower_rank(n, m, stride):
    # The candidate is m + stride*t. On each fixed residue modulo 27
    # its rank is affine: whenever an odd predecessor is legal it wins,
    # since 13*(2*y-1)/3 < 6*2*y. The start's residue is fixed too.
    if m % 3 == 0 or stride % 3:
        return False
    period = 27 // gcd(stride, 27)
    for t in range(period):
        start = n + Q * t
        candidate = m + stride * t
        gap = rank(start) - rank(candidate)
        next_gap = rank(start + period * Q) - rank(candidate + period * stride)
        if gap <= 0 or next_gap < gap:
            return False
    return True


def inverse_search(n, endpoint, stride):
    # Each entry represents a valid inverse word for the whole class.
    stack = [(endpoint, stride, 0)]
    while stack:
        m, step, depth = stack.pop()
        if lower_rank(n, m, step):
            return True
        if depth < 16:
            stack.append((2 * m, 2 * step, depth + 1))
            if m % 3 == 2 and step % 3 == 0:
                stack.append(((2 * m - 1) // 3, 2 * step // 3, depth + 1))
    return False


def certified(n):
    value, stride = n, Q
    for i in range(11):
        if inverse_search(n, value, stride):
            return True
        if i < 10:
            assert stride % 2 == 0
            if value % 2:
                value, stride = (3 * value + 1) // 2, 3 * stride // 2
            else:
                value, stride = value // 2, stride // 2
    return False


if __name__ == "__main__":
    residues = [r for r in range(Q) if r % 3]
    missing = [r for r in residues if not certified(r if r > 2 else r + Q)]
    counts = Counter(r % 27 for r in missing)
    exceptions = [r for r in missing if r % 27 != 17]
    print(f"Certified {len(residues) - len(missing)} of {len(residues)} classes")
    print("Missing classes by residue modulo 27:", dict(sorted(counts.items())))
    print("Missing residues outside 17 modulo 27:", exceptions)
    assert counts == {17: 227, 8: 2} and exceptions == [9215, 23039]
