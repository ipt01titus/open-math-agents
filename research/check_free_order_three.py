"""Finite checks of the S3 shared-origin construction and small upper bounds.

Run with Python 3. No third-party packages. No external input or output files.
The products below compose left-to-right in list order, with the rightmost
permutation acting first. All Boolean addresses are numbered from bit zero.
"""

from itertools import product


def gray(k):
    return [v ^ (v >> 1) for v in range(1 << k)]


def two_blocks(r, s):
    """Visit both Gray paths, sharing the origin. Return (bit, shift) labels."""
    left = gray(r)[::-1]
    right = [v << r for v in gray(s)]
    assert left[-1] == right[0] == 0
    path = left + right[1:]
    assert len(set(path)) == len(path) == (1 << r) + (1 << s) - 1
    # 2 - 2^(-r) sum_A chi - 2^(-s) sum_B chi over F3.
    # Here 2^(-k) = (-1)^k in F3, and vertex zero belongs to both sums.
    coef = {v: 0 for v in path}
    coef[0] = 2
    for k, vertices in ((r, left), (s, right)):
        for v in vertices:
            coef[v] -= (-1) ** k
    labels = []
    for p, q in zip(path, path[1:]):
        edge = p ^ q
        assert edge and not edge & (edge - 1)
        labels.append((edge.bit_length() - 1, coef[p] % 3))
    labels.append((r + s, coef[path[-1]] % 3))
    return labels, path[0], path[-1]


def evaluate(labels, word, z):
    for bit, shift in reversed(labels):
        z = (shift - z if word & (1 << bit) else shift + z) % 3
    return z


def sign(bits):
    return (-1) ** (bin(bits).count("1") % 2)


def verify_all_words(r, s):
    labels, start, end = two_blocks(r, s)
    fresh = 1 << (r + s)
    low = (1 << r) - 1
    high = (fresh - 1) ^ low
    isolated = []
    for word in range(2 * fresh):
        nz = int(bool(word & low)) + int(bool(word & high))
        shift = sign(word & start) * nz
        slope = sign(word & (start ^ end ^ fresh))
        action = tuple(evaluate(labels, word, z) for z in range(3))
        assert action == tuple((slope * z + shift) % 3 for z in range(3))
        if action == (0, 1, 2):
            isolated.append(word)
    assert isolated == [0]
    return 2 * fresh


# Exact search for small upper bounds. Normalize an arbitrary product at the
# target by factoring out its original action and conjugating each alternative
# by the original suffix. Thus a zero bit contributes identity, a one bit
# contributes any element of S3. Renaming the bits permits first occurrences
# in increasing order. Missing variables cannot occur in an isolating query.
# Fixing extra variables to zero preserves isolation, so ruling out m bits
# also rules out every larger input. Identity labels allow shorter products.
GROUP = tuple(product((1, -1), range(3)))  # (+1, 0) is the identity.


def compose(f, g):
    a, b = f
    c, d = g
    return a * c, (a * d + b) % 3


# source[g][h] indexes the unique group element u for which u*g = h.
SOURCE = []
for g in GROUP:
    row = [compose(u, g) for u in GROUP]
    SOURCE.append(tuple(row.index(h) for h in GROUP))


def schedules(length, m, used=0):
    """One representative of each schedule up to a permutation of variables."""
    if used + length < m:
        return
    if length == 0:
        yield ()
        return
    for bit in range(min(used + 1, m)):
        for suffix in schedules(length - 1, m, max(used, bit + 1)):
            yield (bit,) + suffix


def exclude(length, m):
    """Test every normalized label list. Bit w of state[h] means action h on w."""
    all_words = (1 << (1 << m)) - 1
    ones = [sum(1 << w for w in range(1 << m) if w & (1 << i)) for i in range(m)]
    total = 0

    def visit(schedule, j, state):
        nonlocal total
        if j == len(schedule):
            total += 1
            assert state[0] != 1, (length, m, schedule)
            return
        yes = ones[schedule[j]]
        no = all_words ^ yes
        for row in SOURCE:
            updated = tuple((state[h] & no) | (state[row[h]] & yes) for h in range(6))
            visit(schedule, j + 1, updated)

    for schedule in schedules(length, m):
        visit(schedule, 0, (all_words, 0, 0, 0, 0, 0))
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    words = sum(verify_all_words(r, s) for r, s in product(range(1, 7), repeat=2))
    print("Shared-origin Gray construction: 36 pairs, %d words, %d point images"
          % (words, 3 * words))
    for length, m in ((4, 4), (5, 5), (6, 5)):
        count = exclude(length, m)
        print("L=%d, M=%d: %d normalized lists, no isolated target" % (length, m, count))


if __name__ == "__main__":
    main()
