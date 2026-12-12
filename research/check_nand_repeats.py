"""Finite checks for one-hot NAND recognition with repeated fixed probes."""
from collections import Counter
from itertools import permutations, product


def dyadic(schedule, n, k, m):
    """Average over root offsets and ordered target pairs, with integer arithmetic."""
    r = len(schedule)
    assert set(schedule) == set(range(n)) and r <= k * n
    assert m > 0 and not m & (m - 1)
    pairs = n * (n - 1)
    trials = m * pairs
    hits = Counter()
    mixed = colorings = 0
    checked = set()

    for offset in range(m):
        for i, j in permutations(range(n), 2):
            cuts, leaves = [], []

            def visit(a, width):
                nonlocal mixed
                block = set(schedule[max(a, 0):max(0, min(a + width, r))])
                if i not in block or j not in block:
                    if block:
                        leaves.append(block)
                    return
                mixed += 1
                half = width // 2
                assert half > 0
                if 0 < a + half < r:
                    cuts.append(a + half)
                visit(a, half)
                visit(a + half, half)

            for start in range(-offset, r, m):
                if start > 0:
                    cuts.append(start)
                visit(start, m)
            # Cut b follows the first b real probes. Padding has no cost.
            assert len(set(cuts)) == len(cuts) == len(leaves) - 1
            hits.update(cuts)
            sig = tuple(sum(1 << t for t, block in enumerate(leaves) if x in block)
                        for x in range(n))
            assert all(sig) and not sig[i] & sig[j]
            colors = 1 << len(leaves)
            colorings += colors
            if sig in checked:
                continue
            checked.add(sig)
            counts = [bin(s).count("1") for s in sig]
            expected = sum(colors >> (counts[x] + counts[y])
                           for x, y in permutations(range(n), 2) if not sig[x] & sig[y])
            observed = sum(sum(s & red == s for s in sig) * sum(s & red == 0 for s in sig)
                           for red in range(colors))
            assert observed == expected

    assert mixed * (n - 1) <= trials * 2 * k * m
    # Checking every unit cost vector proves the bound for all nonnegative costs.
    for b in range(1, r):
        assert hits[b] <= pairs + 2 * m**2
    cost = {b: (b*b + 3*b + 1) % 17 for b in range(1, r)}
    weighted = sum(cost[b] * hits[b] for b in cost)
    assert weighted <= (pairs + 2 * m**2) * sum(cost.values())
    print(f"N={n}, R={r}, m={m}: {trials} forests, {mixed} splits, "
          f"{len(checked)} signature lists, {colorings} colorings, weighted sum {weighted}")


def affine_moments():
    """Two independent affine injections from a four-symbol row into eight slots."""
    n, d = 8, 4
    maps = [(x, x ^ a, x ^ b, x ^ a ^ b)
            for x in range(n) for a, b in permutations(range(1, n), 2)]
    # Histograms of the four symbol slots landing in each prescribed subset.
    hist = [Counter(sum(1 << i for i, y in enumerate(f) if mask & (1 << y))
                    for f in maps) for mask in range(1 << n)]
    trials = len(maps)**2
    for sides in product("PQE", repeat=n):
        p, q = (sum(1 << i for i, c in enumerate(sides) if c == t) for t in "PQ")
        a, b = sides.count("P"), sides.count("Q")
        first = second = 0
        for u, m in hist[p].items():
            for v, r in hist[q].items():
                good = bin(u & v).count("1")
                first += good * m * r
                second += good * (good - 1) * m * r
        assert first * n**2 == trials * d * a * b
        assert second * (n * (n-1))**2 == trials * d * (d-1) * a * (a-1) * b * (b-1)
        assert second * d * trials <= (d-1) * first**2  # nonpositive covariance
    print(f"{trials} independent injection pairs, {3**n} partitions, exact moments")


def shared_affine():
    """Addresses are (side, common bit, suffix). Both sides use one permutation."""
    n, d = 8, 2
    maps = [[offset ^ (a if i & 1 else 0) ^ (b if i & 2 else 0) ^ (c if i & 4 else 0)
             for i in range(n)]
            for a, b, c in permutations(range(1, n), 3) if a ^ b != c
            for offset in range(n)]
    trials = len(maps)
    assert trials == 1344 and all(len(set(f)) == n for f in maps)
    # Store a bit per permutation so a union of misses keeps the dependence.
    misses = {}
    for side, common in product(range(2), repeat=2):
        j = 4 * side + 2 * common
        slots = [(1 << f[j]) | (1 << f[j+1]) for f in maps]
        for mask in range(1 << n):
            size = bin(mask).count("1")
            hits = [bin(mask & pair).count("1") for pair in slots]
            assert sum(hits) * n == trials * d * size
            assert sum(h * (h-1) for h in hits) * n * (n-1) == trials * d * (d-1) * size * (size-1)
            misses[side, common, mask] = sum(1 << i for i, h in enumerate(hits) if h == 0)
    nonempty = 0
    for sides in product("PQE", repeat=n):
        a, b = sides.count("P"), sides.count("Q")
        if not a or not b:
            continue
        nonempty += 1
        p, q = (sum(1 << i for i, c in enumerate(sides) if c == t) for t in "PQ")
        failed = 0
        for common in range(2):
            left, right = misses[0, common, p], misses[1, common, q]
            missing = bin(left | right).count("1")
            # With only two suffixes the reciprocal bound can exceed one.
            # Also check the sharper union bound from the exact miss probabilities.
            numerator = (n-a)*(n-a-1) + (n-b)*(n-b-1)
            assert missing * n * (n-1) <= trials * numerator
            failed += missing
        # E[fraction missing] <= 1/mu_P + 1/mu_Q, with mu_P=d*a/n.
        assert failed * d * a * b <= 2 * trials * n * (a + b)
    print(f"{trials} shared affine permutations, {3**n} partitions, "
          f"{nonempty} with both sides nonempty")


def bit_sliced():
    """Addresses are (side, row, low, common, private). Run all 32 in parallel."""
    mask = (1 << 32) - 1

    def nand(x, y):
        return mask ^ (x & y)

    def xor(x, y):
        t = nand(x, y)
        return nand(nand(x, t), nand(y, t))

    side, row, low, common, private = [sum(1 << a for a in range(32) if a & (1 << j))
                                       for j in reversed(range(5))]
    rows = (mask ^ row, row)
    # Pattern p encodes its two outputs at low=0 and low=1.
    patterns = (0, mask ^ low, low, mask)
    bank = [[nand(r, pattern) for pattern in patterns] for r in rows]

    def lookup(bits):
        acc = rows[0]
        for i in range(2):
            word = (bits >> (2*i)) & 3
            # The first row sees one more toggle after its own NAND.
            acc = nand(acc, bank[i][word ^ (3 if i == 0 else 0)])
        return acc

    for payload in range(1 << 12):
        shared, left, right = (lookup(payload >> (4*j)) for j in range(3))
        chosen = nand(nand(mask ^ side, left), nand(side, right))
        same_c = mask ^ xor(shared, common)
        same_z = mask ^ xor(chosen, private)
        result = mask ^ nand(same_c, same_z)
        expected = 0
        for s, label in product(range(2), range(4)):
            c = (payload >> label) & 1
            z = (payload >> (4*(s+1) + label)) & 1
            expected |= 1 << (16*s + 4*label + 2*c + z)
        assert result == expected
    print(f"{1<<12} bit-sliced payloads, {32<<12} output bits")


def one_hot_bank():
    """Each of four rows chooses two binary symbols. Evaluate 16 addresses in parallel."""
    mask = (1 << 16) - 1

    def nand(x, y):
        return mask ^ (x & y)

    rows = [15 << (4 * i) for i in range(4)]
    high = [0x3333, 0xCCCC]
    low = [0x5555, 0xAAAA]
    bank = [[row & h for h in high] for row in rows]
    even = rows[0] | rows[2]
    encodings = {}
    for symbols in product(product(range(2), repeat=2), repeat=4):
        acc = even
        for i, (p, z) in enumerate(symbols):
            u = nand(bank[i][p], low[z])
            acc = nand(acc, u)
        # One final XOR with the even-row indicator undoes the remaining toggles.
        common = nand(acc, even)
        result = nand(nand(acc, common), nand(even, common))
        word = tuple(2*p + z for p, z in symbols)
        assert result == sum(1 << (4*i + col) for i, col in enumerate(word))
        encodings[word] = result
    assert len(encodings) == 4**4
    print(f"{len(encodings)} NAND words, {16*len(encodings)} output bits")
    return encodings


def splice(bank):
    """Two disjoint affine images. At a fixed transcript each splice must replay."""
    f = [j ^ (j >> 1) for j in range(16)]
    g = [16 | (j ^ ((j << 1) & 15)) for j in range(16)]
    assert len(set(f + g)) == 32
    p = {f[j] for j in range(16) if j % 4 != 3}
    q = {g[j] for j in range(16) if j % 4 != j // 4}
    e = set(range(32)) - p - q
    allowed = [[j for j in range(4) if f[4*i+j] in p and g[4*i+j] in q]
               for i in range(4)]
    words = list(product(*allowed))
    left, right = {}, {}
    for word in words:
        left[word], right[word] = (sum(1 << a for j, a in enumerate(image)
                                       if bank[word] & (1 << j)) for image in (f, g))
    tables = [left[w] | right[w] for w in words]
    assert len(set(tables)) == len(words)
    assert all(not x & (1 << i) for x in tables for i in e)

    # Read each side twice and check equality of the parity of the odd symbols.
    blocks = [sorted(p | e), sorted(q | e), sorted(p), sorted(q)]
    odd = set(f[1::2] + g[1::2])

    def run(x):
        state, trace = 0, []
        for b, block in enumerate(blocks):
            for i in block:
                if i in odd:
                    state ^= (x >> i) & 1
            if b % 2 and state:
                return None
            trace.append(state)
        return tuple(trace[:-1])

    traces = {w: run(x) for w, x in zip(words, tables)}
    assert None not in traces.values()
    mixed, accepted = set(), set()
    for x, y in product(words, repeat=2):
        z = left[x] | right[y]
        assert z not in mixed
        mixed.add(z)
        if traces[x] == traces[y]:
            assert run(z) == traces[x]
            accepted.add(z)
    t = len(set(traces.values()))
    assert len(accepted) > len(words) and len(accepted) * t >= len(words)**2
    print(f"{len(words)} labels, {len(mixed)} distinct splices, "
          f"{len(accepted)} matching across {t} transcripts")


if __name__ == "__main__":
    dyadic(list(range(8)), 8, 1, 4)
    dyadic(list(range(16)) * 2, 16, 2, 8)
    dyadic([0] * 16 + list(range(16)) + [0] * 16, 16, 3, 8)
    affine_moments()
    shared_affine()
    bit_sliced()
    splice(one_hot_bank())
