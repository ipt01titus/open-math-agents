"""Reproduce the 10,000-odd-step certificate and the earlier 314 residual cases.

Run with Python 3 from any directory. All arithmetic is integral.
"""

from growing_sieve import least_two_odd, survives


EVEN_ROWS = ((1, 1), (2, 3), (1, 3), (1, 1), (4, 9),
             (1, 3), (1, 1), (2, 3), (2, 9))


def weights(value):
    return (1, 1) if value % 2 else EVEN_ROWS[(value // 2) % 9]


def threshold_bound(max_odd):
    """Maximum sufficient starting size over the specified odd counts."""
    maximum = 0
    three_power = 1
    for odd_count in range(max_odd + 1):
        for a, b in sorted(set(EVEN_ROWS)):
            z = a * three_power
            exponent = (z // b).bit_length()
            y = b << exponent
            candidate = 1 + odd_count * y // (3 * (y - z))
            if candidate > maximum:
                maximum = candidate
                record = (odd_count, a, b, exponent)
        three_power *= 3
    return maximum, record


def check_small_starts(limit):
    """Replay arithmetic progressions through their first predicted crossing.

    At each node start = n + u*i and state = y + v*i for 0 <= i <= last.
    Powers encode the shared prefix. Splitting fixes the residue mod 18 and
    hence the next rule for every surviving index of a nonsingleton node.
    """
    leaves = 0
    covered = 0
    longest = 0

    def visit(n, y, u, v, three_power, two_power, last, time):
        nonlocal leaves, covered, longest
        while True:
            if last and v % 2:
                visit(n, y, 2*u, 2*v, three_power, two_power, last//2, time)
                visit(n+u, y+v, 2*u, 2*v, three_power, two_power, (last-1)//2, time)
                return
            a, b = weights(y)
            if a * three_power < b * two_power:
                # The two endpoints suffice since the difference is affine.
                assert a*y < b*n
                assert a*(y+v*last) < b*(n+u*last)
                leaves += 1
                covered += last + 1
                longest = max(longest, time)
                return
            if y % 2:
                y = 3*y + 1
                v *= 3
                three_power *= 3
            else:
                y //= 2
                v //= 2
                two_power *= 2
            time += 1

    for n in range(2, min(limit+1, 11)):
        visit(n, n, 9, 9, 1, 1, (limit-n)//9, 0)
    assert covered == limit - 1
    return covered, leaves, longest


def residual_cases(limit=1_000_000):
    survivors = early = 0
    record = (0,)
    maximum_odd = 0
    for n in range(2, limit+1):
        if not survives(n, 64):
            continue
        survivors += 1
        y = n
        odd = even = 0
        while True:
            a, b = weights(y)
            count_hit = a * 3**odd < b * 2**even
            source = y if y % 2 else least_two_odd(y//2)
            assert count_hit == (source < n)
            if count_hit:
                early += y >= n
                maximum_odd = max(maximum_odd, odd)
                record = max(record, (odd+even, n, odd, even, y, source))
                break
            if y % 2:
                y = 3*y + 1
                odd += 1
            else:
                y //= 2
                even += 1
    return survivors, early, maximum_odd, record


if __name__ == "__main__":
    bound, row = threshold_bound(10_000)
    assert (bound, row) == (7_800_542, (9618, 2, 9, 15242))
    print("Sufficient size and extremal row (p, a, b, e):", bound, row)
    certificate = check_small_starts(bound-1)
    assert certificate == (7_800_540, 131_353, 364)
    print("Certified starts, progression leaves, maximum first time:", certificate)
    residual = residual_cases()
    assert residual == (314, 236, 110, (284, 667375, 110, 174, 848188, 282729))
    print("Survivors, meetings before descent, maximum p, longest case:", residual)
