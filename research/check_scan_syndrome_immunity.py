"""Independent exhaustive checks of raw tables, Walsh levels and SAT count recovery."""
from itertools import product
from random import Random

from scan_common_hyperplane import common_plane, plane_witness, same_language
from scan_permutation_text import runs
from scan_syndrome_immunity import accepted_count, extremal_lift, recover_intersection, syndrome_lift
from scan_unique_isolation import compile_isolated


def weight(x):
    return bin(x).count("1")


def walsh(values):
    data = list(map(int, values))
    step = 1
    while step < len(data):
        for i in range(0, len(data), 2 * step):
            for j in range(i, i + step):
                lo, hi = data[j], data[j + step]
                data[j], data[j + step] = lo + hi, lo - hi
        step *= 2
    return data


def audit(rows, level, extremal, expected):
    m = len(rows)
    assert sorted(i for i, _ in rows) == list(range(m))
    truth = [runs(rows, x) for x in range(1 << m)]
    assert truth == [expected(x) for x in range(1 << m)]
    coeff = walsh(truth)
    assert coeff[0] == accepted_count(rows) == 1 << (m - 2)
    support = {weight(s) for s in range(1, len(coeff)) if coeff[s]}
    assert min(support) == level
    if extremal:
        assert support == {level}
        for x in range(1 << m):
            assert sum(truth[x ^ (1 << i)] for i in range(m)) == (0 if truth[x] else m // 3)
    return truth


def check_pair(pair, length):
    left, right = pair
    h = len(left)
    ordinary = sum(runs(left, x) and runs(right, x) for x in range(1 << h))
    def phase(x):
        block = (1 << length) - 1
        p, q, r = [weight((x >> (h + i * length)) & block) % 2 for i in range(3)]
        return (p ^ r) + 2 * (q ^ r)
    truth = []
    for rows, offset in ((left, 1), (right, 2)):
        lifted = syndrome_lift(rows, length, offset)
        assert max(len(cols[0]) for _, cols in lifted) == 4
        truth.append(audit(lifted, 2 * length, False,
                           lambda x: phase(x) == (0 if runs(rows, x) else offset)))
    assert sum(a and b for a, b in zip(*truth)) == ordinary << (3 * length - 2)

    def decode(x):
        u = v = 0
        for i in range(h + 1):
            a, b, c = [(x >> (3 * i + j)) & 1 for j in range(3)]
            u |= (a ^ c) << i
            v ^= b ^ c
        return u, v

    truth = []
    extremal = []
    for rows in pair:
        def expected(x):
            u, v = decode(x)
            return weight(u) % 2 == 0 and v == runs(rows, u)
        lifted = extremal_lift(rows)
        extremal.append(lifted)
        assert max(len(cols[0]) for _, cols in lifted) <= 24
        truth.append(audit(lifted, 2 * (h + 1), True, expected))
    joint = sum(a and b for a, b in zip(*truth))
    assert recover_intersection(h, accepted_count(left), accepted_count(right), joint) == ordinary
    found = plane_witness(*extremal)
    assert (found is not None) == bool(joint)
    assert found is None or all(runs(table, found) for table in extremal)
    assert bool(joint) == any(runs(left, w) == runs(right, w) for w in range(1 << h))
    guard = extremal_lift([(i, ((0, 1, 2), (0, 1, 2))) for i in range(h)])
    triple_joint = sum(a and b and runs(guard, x) for x, (a, b) in enumerate(zip(*truth)))
    assert triple_joint == ordinary << (2 * h + 1)
    return ordinary


def unary(table):
    return [(0, tuple((int(not answer),) * 3 for answer in table))]


def random_core(h, rng):
    order = list(range(h))
    rng.shuffle(order)
    return [(i, tuple(tuple(rng.randrange(3) for _ in range(3)) for _ in (0, 1))) for i in order]


def truth_scan(m, subset, order):
    # Independently compile a small truth table in any prescribed variable order.
    rows = []
    for j, i in enumerate(order):
        cols = []
        for bit in (0, 1):
            col = []
            for prefix in range(1 << j):
                following = prefix | (bit << j)
                if j + 1 == m:
                    word = sum(((following >> k) & 1) << coord for k, coord in enumerate(order))
                    following = int(word not in subset)
                col.append(following)
            cols.append(tuple(col))
        rows.append((i, tuple(cols)))
    return rows


def check_hulls():
    from itertools import combinations
    pairs = 0
    for m, size in ((2, 1), (3, 2)):
        sets = [set(xs) for xs in combinations(range(1 << m), size)]
        for left, right in product(sets, repeat=2):
            a = truth_scan(m, left, list(range(m)))
            b = truth_scan(m, right, list(reversed(range(m))))
            plane = common_plane(a, b)
            normals = [(mask, bit) for mask in range(1, 1 << m) for bit in (0, 1)
                       if all(weight(x & mask) % 2 == bit for x in left | right)]
            assert (plane in normals) if normals else plane is None
            assert same_language(a, b) == (left == right)
            if normals:
                found = plane_witness(a, b)
                assert (found in left & right) if left & right else found is None
            pairs += 1
    return pairs


if __name__ == "__main__":
    unary_scans = [unary(table) for table in product((False, True), repeat=2)]
    for pair in product(unary_scans, repeat=2):
        check_pair(pair, 2)
    rng = Random(742513)
    for h, trials in ((2, 6), (3, 2)):
        for _ in range(trials):
            check_pair((random_core(h, rng), random_core(h, rng)), h + 1)
    for n, clauses, want in ((1, [(1,)], 1), (1, [(1,), (-1,)], 0), (2, [(1, -2)], 3),
                             (2, [(1, -2), (2,)], 1)):
        pair, _ = compile_isolated(n, clauses, [])
        assert check_pair(pair, 1) == want
    print("28 core pairs passed raw truth tables, quarter density, exact Walsh levels and both pair counts and the three-scanner guard.")
    print("Both satisfiable and unsatisfiable formulas checked. Extremal neighbor counts checked at every vertex.")
    from check_scan_cubic_quotient import EXAMPLE
    from scan_cubic_quotient import CAP, UNIQUE, padded, scanners
    for core in (CAP, UNIQUE, EXAMPLE, padded(EXAMPLE)):
        assert common_plane(*scanners(core)) is None
    print("Four previous cubic examples have full affine hull, including the 997-bit benchmark.")
    print(f"{check_hulls()} quarter-density pairs passed independent affine hull, equality and witness checks.")
