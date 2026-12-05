"""Finite two-clock certificates and their exact density on all positive inputs."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import cache


def catalogue(limit, ternary_depth, query=None):
    # Store the first origin of each value, and both counts at its first visit.
    origins = {1: (1, 0, 0), 4: (1, 1, 0), 2: (1, 1, 1)}
    rows = set()
    witness = None
    max_target = max_source = max_binary = max_ternary = pure = 0
    for start in range(2, limit + 1):
        y, p, e = start, 0, 0
        while y not in origins:
            origins[y] = start, p, e
            if y % 2:
                y = 3 * y + 1
                p += 1
            else:
                y //= 2
                e += 1
            if p + e > 10000:
                raise RuntimeError(f"Unfinished orbit at {start}")
        smaller, b, f = origins[y]
        if smaller >= start:
            raise RuntimeError(f"Found no smaller source for {start}")
        a = max(b - p, 0)
        source_increment = (3 ** max(p - b, 0)) << (f + 1)
        target_increment = (3 ** a) << (e + 1)
        if source_increment >= target_increment:
            raise RuntimeError(f"Strict slope condition failed at {start}")
        max_target = max(max_target, p + e)
        max_source = max(max_source, b + f)
        max_binary = max(max_binary, e + 1)
        max_ternary = max(max_ternary, a)
        pure += int(a == 0)
        if a <= ternary_depth:
            rows.add((e + 1, start % (1 << (e + 1)), a, start % (3 ** a)))
        if query is not None and witness is None and query >= start:
            if query == start or (a <= ternary_depth and (query - start) % target_increment == 0):
                multiple = (query - start) // target_increment
                witness = (p + e, b + f, smaller + source_increment * multiple)
    return rows, (max_target, max_source, max_binary, max_ternary, pure), witness


def iterate(start, time):
    for _ in range(time):
        start = 3 * start + 1 if start % 2 else start // 2
    return start


def certify_input(n, deadline, witness):
    y = n
    for i in range(1, deadline + 1):
        y = iterate(y, 1)
        if y < n:
            if witness is None or i <= witness[0]:
                witness = (i, 0, y)
            break
    if witness is None:
        return None
    i, s, x = witness
    common = iterate(n, i)
    assert 0 < x < n and iterate(x, s) == common
    return i, s, x, common


def direct_survival(deadline):
    """Conditional mass of words with no strict multiplicative descent by the deadline."""
    @cache
    def tail(k, p):
        if k + p > deadline:
            return Fraction(1)
        if 3 ** p < 1 << k:
            return Fraction(0)
        if k + p == deadline:
            return Fraction(1)
        return (tail(k + 1, p) + tail(k + 1, p + 1)) / 2

    def conditional(k, residue):
        p = 0
        y = residue
        for j in range(1, k + 1):
            odd = y % 2
            p += odd
            y = (3 * y + 1) // 2 if odd else y // 2
            if j + p > deadline:
                return Fraction(1)
            if 3 ** p < 1 << j:
                return Fraction(0)
        return tail(k, p)
    return conditional


def check_direct_recurrence():
    """Compare every short prefix against exhaustive ordinary-step simulation."""
    for deadline in range(1, 13):
        conditional = direct_survival(deadline)
        counts = defaultdict(int)
        for residue in range(1 << deadline):
            y, p, e = residue, 0, 0
            for _ in range(deadline):
                if y % 2:
                    y = 3 * y + 1
                    p += 1
                else:
                    y //= 2
                    e += 1
                if 3 ** p < 1 << e:
                    break
            else:
                for k in range(min(deadline, 4) + 1):
                    counts[k, residue % (1 << k)] += 1
        for k in range(min(deadline, 4) + 1):
            for r in range(1 << k):
                assert conditional(k, r) == Fraction(counts[k, r], 1 << (deadline - k))


def density(rows, ternary_depth, weight=None):
    """Add the new ternary classes at each binary prefix exactly once."""
    width = 3 ** ternary_depth
    masks = {}
    local = defaultdict(int)
    for k, r, a, b in rows:
        key = a, b
        if key not in masks:
            masks[key] = sum(1 << j for j in range(b, width, 3 ** a))
        local[k, r] |= masks[key]
    cumulative = {}
    depth = max(k for k, _ in local)
    numerator = 0
    for (k, r), mask in sorted(local.items()):
        inherited = 0
        for j in range(k - 1, 0, -1):
            parent = (j, r % (1 << j))
            if parent in cumulative:
                inherited = cumulative[parent]
                break
        count = (mask & ~inherited).bit_count() << (depth - k)
        if count:
            numerator += count if weight is None else count * weight(k, r)
        cumulative[k, r] = inherited | mask
    return Fraction(numerator, width << depth)


def interval_density(rows, ternary_depth):
    """Check all rows independently by reversing binary digits into intervals."""
    depth = max(k for k, _, _, _ in rows)
    intervals = []
    for k, r, a, b in rows:
        reverse = int(format(r, f"0{k}b")[::-1], 2)
        left = reverse << (depth - k)
        intervals.append((left, left + (1 << (depth - k)), 3 ** a, b))
    intervals.sort()
    width = 3 ** ternary_depth
    total = 0
    for v in range(width):
        end = 0
        for left, right, modulus, residue in intervals:
            if right > end and v % modulus == residue:
                total += right - max(left, end)
                end = right
    return Fraction(total, width << depth)


def brute_density(rows, ternary_depth):
    """Check the counting method by direct enumeration for a small truncation."""
    truncated = [row for row in rows if row[0] <= 9 and row[2] <= 2]
    A = min(ternary_depth, 2)
    K = max(row[0] for row in truncated)
    marked = set()
    for k, r, a, b in truncated:
        marked.update((u, v) for u in range(r, 1 << K, 1 << k)
                      for v in range(b, 3 ** A, 3 ** a))
    assert density(truncated, A) == Fraction(len(marked), (1 << K) * 3 ** A)


def first_miss():
    """Find the least failure of 271. Independently exclude every earlier hit."""
    def step(z):
        return 3 * z + 1 if z % 2 else z // 2

    values = {1, 2, 4}
    n = 1_027_431
    for start in range(2, n + 1):
        y = start
        path = []
        while y not in values:
            path.append(y)
            y = step(y)
            if len(path) > 10000:
                raise RuntimeError(f"Unfinished orbit at {start}")
        if start < n:
            assert len(path) <= 271
        else:
            assert (len(path), path[-1], y) == (297, 2_478_956, 1_239_478)
            assert step(413_159) == y
        values.update(path)
    # Smaller starts cannot reach the penultimate state, by strong induction.
    for start in range(2, n):
        y = start
        for _ in range(1000):
            if y < start:
                break
            assert y != 2_478_956
            y = step(y)
        else:
            raise RuntimeError(f"Unfinished descent at {start}")
    # Check the data for the lift of the 297-step obstruction.
    z, odds = n, 0
    for _ in range(296):
        odds += z % 2
        z = step(z)
    assert (z, odds, 296 - odds) == (2_478_956, 115, 181)
    assert (z * 2 ** 181 - 1) // 3 ** 115 == n + 2
    for source in range(n, n + 3):
        y, occurrences = source, []
        for t in range(1000):
            if y == 1:
                break
            if y == z:
                occurrences.append(t)
            y = step(y)
        else:
            raise RuntimeError(f"Unfinished terminal check at {source}")
        assert occurrences == ([296] if source == n else [])
    assert 2 * 3 ** 114 < 2 ** 183
    return n, 297, 413_159, 1_239_478


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--limit", type=int, default=1000000)
    ap.add_argument("--ternary-depth", type=int, default=6)
    ap.add_argument("--check-first-miss", action="store_true")
    ap.add_argument("--start", type=int, help="check one input and print an explicit meeting")
    args = ap.parse_args()
    if args.limit < 2 or not 0 <= args.ternary_depth <= 8:
        ap.error("require limit >= 2 and ternary depth between 0 and 8")
    if args.start is not None and args.start < 2:
        ap.error("start must be greater than one")
    rows, stats, witness = catalogue(args.limit, args.ternary_depth, args.start)
    brute_density(rows, args.ternary_depth)
    print("Maximum target time, source time, binary and ternary exponents, binary-only starts:", stats)
    value = density(rows, args.ternary_depth)
    assert interval_density(rows, args.ternary_depth) == value
    print("Retained congruence rows:", len(rows))
    print("Exact density of their union:", value)
    print("Percentage:", float(value * 100))
    check_direct_recurrence()
    survivor = direct_survival(stats[0])
    direct_miss = survivor(0, 0)
    extra = density(rows, args.ternary_depth, survivor)
    combined = 1 - direct_miss + extra
    print("Direct-test miss density:", direct_miss)
    print("Additional density from the source rows:", extra)
    print("Combined density:", combined)
    print("Combined percentage:", float(combined * 100))
    if args.start is not None:
        certificate = certify_input(args.start, stats[0], witness)
        print("Input:", args.start)
        print("Target time, source time, smaller start and common value:", certificate)
        if certificate is None:
            print("These finite tests did not certify the input.")
    if args.check_first_miss:
        print("First failure of 271, exact time, source, and common vertex:", first_miss())
