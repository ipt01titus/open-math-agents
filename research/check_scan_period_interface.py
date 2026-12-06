"""Cross-check XOR transporters, exact counts, witness reconstruction and coNP reduction."""

import argparse
import random
from collections import Counter
from itertools import product

from scan_period_interface import (
    Flat, OrbitList, combine, echelon, find_witness, glue, intersect,
    outside_witness, periods, reduce_vector, solve,
)
from scan_permutation_text import runs, serialized
from scan_hidden_periods import hidden_period_instance, visible_period_sat
from scan_unique_isolation import compile_isolated
from scan_rows_to_3sat import clause_at, clause_count, variable_count


def span(basis):
    return {combine(basis, mask) for mask in range(1 << len(basis))}


def points(flat):
    return set() if flat is None else {flat.origin ^ x for x in span(flat.basis)}


def random_table(n, width, rng):
    order = list(range(n))
    rng.shuffle(order)
    return [(i, tuple(tuple(rng.randrange(width) for _ in range(width)) for _ in range(2)))
            for i in order]


def all_shifts(table):
    truth = [runs(table, w) for w in range(1 << len(table))]
    return {t for t in range(len(truth)) if all(f == truth[w ^ t] for w, f in enumerate(truth))}


def check_pair(left, right, stats):
    n = len(left)
    expected = sum(runs(left, w) and runs(right, w) for w in range(1 << n))
    for table in (left, right):
        basis = periods(table)
        assert span(basis) == all_shifts(table)
        assert len(span(basis)) == 1 << len(basis)
        orbits = OrbitList(table, basis)
        raw_yes = sum(runs(table, w) for w in range(1 << n))
        assert orbits.size * orbits.orbit_size == min(raw_yes, (1 << n) - raw_yes)
        stats["period groups versus all shifts"] += 1
    selected = find_witness(left, right)
    assert (selected is not None) == bool(expected)
    if selected is not None:
        assert runs(left, selected) and runs(right, selected)
    stats["automatic witness selections"] += 1
    for a, b in ((left, right), (right, left)):
        word = outside_witness(a, b)
        assert (word is not None) == bool(expected)
        if word is not None:
            assert runs(a, word) and runs(b, word)
        stats["one-sided searches with truncated residue sets"] += 1
    for method in ("syndromes", "orbits", "auto"):
        result = solve(left, right, method)
        assert result.count == expected
        if expected:
            assert runs(left, result.witness) and runs(right, result.witness)
        else:
            assert result.witness is None
        stats["exact decisions and word counts"] += 1


def matched_difference(pairs):
    first = ((0, 0, 2), (1, 1, 2))
    second = ((0, 2, 2), (2, 0, 2))
    rows = []
    for i, j in pairs:
        rows.extend([(i, first), (j, second)])
    k, cols = rows[-1]
    rows[-1] = (k, tuple(tuple(2 if s == 0 else 0 if s == 2 else 1 for s in col) for col in cols))
    return rows


def except_point(n, point, reverse):
    rows = []
    for i in (reversed(range(n)) if reverse else range(n)):
        b = (point >> i) & 1
        rows.append((i, tuple((0 if j == b else 1, 1, 2) for j in (0, 1))))
    i, cols = rows[-1]
    rows[-1] = i, tuple(tuple(1 - q if q < 2 else 2 for q in col) for col in cols)
    return rows


def trace_cnf(tables):
    n = len(tables[0])
    def at(side, i):
        return tables[side][i]
    return variable_count(n), [clause_at(n, at, (0, 0), ((0,), (0,)), j) for j in range(clause_count(n))]


def sat(binary, size, clauses):
    import subprocess
    data = [f"p cnf {size} {len(clauses)}"] + [" ".join(map(str, c)) + " 0" for c in clauses]
    out = subprocess.run([binary, "-q"], input="\n".join(data) + "\n", text=True, capture_output=True)
    assert out.returncode in (10, 20), out.stderr
    return out.returncode == 10


def guarded_checks(rng, stats, binary):
    for n in range(1, 6):
        for trial in range(22):
            clauses = [tuple(rng.choice((-1, 1)) * rng.randint(1, n) for _ in range(rng.randint(1, 3)))
                       for _ in range(trial % 6)]
            if trial % 7 == 0:
                clauses.extend(((1,), (-1,)))
            solutions = [x for x in range(1 << n) if all(any(((x >> (abs(l)-1)) & 1) == (l > 0) for l in c)
                                                         for c in clauses)]
            tables, owners, z = hidden_period_instance(n, clauses, 1)
            for w in (0, 1 << z):
                assert all(runs(table, w) for table in tables)
            for assignment in range(1 << (n+2)):
                word = sum(((assignment >> v) & 1) << i for i, v in enumerate(owners))
                answer = all(runs(table, word) for table in tables)
                t, switch = (assignment >> n) & 1, (assignment >> (n+1)) & 1
                x = assignment % (1 << n)
                assert answer == ((not t and x == 0) or (t and not switch and x in solutions))
            if len(owners) <= 14:
                change = any(all(runs(table, w) for table in tables) !=
                             all(runs(table, w ^ (1 << z)) for table in tables) for w in range(1 << len(owners)))
                assert change == bool(solutions)
                stats["joint-period tests on all raw words"] += 1
            if binary:
                # A word accepted before the flip and rejected afterwards. B is invariant
                # since the designated coordinate occurs only once in its variable group.
                # A stays deterministic; complement its final condition for the shifted run.
                nbits = len(owners)
                size, cnf = trace_cnf(tables)
                modified = [(i, tuple(reversed(cols)) if i == z else cols) for i, cols in tables[0]]
                for j in range(10 * nbits + 8):
                    clause = clause_at(nbits, lambda side, i: modified[i], (0, 0), ((1, 2), (0,)), j)
                    cnf.append(tuple((1 if l > 0 else -1) * (abs(l) + (size-nbits if abs(l)>nbits else 0))
                                     for l in clause))
                assert sat(binary, 2*size - nbits, cnf) == bool(solutions)
                stats["SAT checks for a word changed by the flip"] += 1


def all_joint_periods(left, right):
    accepted = {w for w in range(1 << len(left)) if runs(left, w) and runs(right, w)}
    assert 0 in accepted
    return accepted, {u for u in accepted if all(x ^ u in accepted for x in accepted)}


def gap_checks(stats):
    for clauses in ((), ((1,),), ((1,), (-1,)), ((),), ((1, -1),)):
        sat_words = [x for x in (0, 1) if all(any(x == (l > 0) for l in c) for c in clauses)]
        for pad in (1, 2, 4):
            (left, right), owners, h = hidden_period_instance(1, clauses, pad)
            accepted, joint = all_joint_periods(left, right)
            subcube = {i << h for i in range(1 << pad)}
            assert subcube <= accepted
            assert len(accepted) == (1 << pad) + len(sat_words)
            assert joint == ({0} if sat_words else subcube)
            for delta in subcube - {0}:
                assert sum((w ^ delta) not in accepted for w in accepted) == len(sat_words)
                stats["directional loss counts"] += 1
            assert span(periods(left)) & span(periods(right)) == {0}
            stats["complete hidden period groups on raw descriptions"] += 1
        (_, _), _, base = hidden_period_instance(1, clauses)
        pad = 99 * base
        (left, right), owners, h = hidden_period_instance(1, clauses, pad)
        assert len(left) == 100 * h and pad * 100 == 99 * len(left)
        for mask in (1 << h, 1 << (len(left)-1), ((1 << pad)-1) << h):
            assert all(runs(table, mask) for table in (left, right))
            # The left scanner alone can read inconsistent t copies to activate its trailer.
            active = 1 << (h - 1)
            assert runs(left, active) and not runs(left, active ^ mask)
        if sat_words:
            x = sat_words[0] | 2
            word = sum(((x >> v) & 1) << i for i,v in enumerate(owners))
            assert all(runs(table,word) for table in (left,right))
            assert not runs(left, word ^ (1 << h))
        stats["ninety-nine-percent subcube descriptions"] += 1


def sign_checks(rng, stats):
    for n in range(1, 6):
        for trial in range(16):
            clauses = [tuple(rng.choice((-1, 1)) * rng.randint(1, n) for _ in range(rng.randint(1, 3)))
                       for _ in range(trial % 6)]
            (test, affine), owners = compile_isolated(n, clauses, [])
            flipped = affine.copy()
            i, cols = flipped[-1]
            flipped[-1] = (i, tuple(tuple(int(q == 0) for q in col) for col in cols))
            positive = sum(all(any(((x >> (abs(l)-1)) & 1) == (l > 0) for l in c) for c in clauses)
                           for x in range(1 << n))
            states = [1, 0, 0]
            for _, cols in test:
                following = [0, 0, 0]
                for col in cols:
                    for q, dest in enumerate(col):
                        following[dest] += states[q]
                states = following
            expected = states[0] - positive
            rep = outside_witness(flipped, test)
            assert (rep is not None) == bool(expected)
            if rep is not None:
                assert runs(test, rep) and runs(flipped, rep)
            if len(owners) <= 14:
                assert sum(runs(test, w) and runs(flipped, w) for w in range(1 << len(owners))) == expected
            assert OrbitList(flipped, periods(flipped)).suffix[0][0][1] == 1
            stats["decision/counting sign reductions"] += 1


def visible_checks(stats, binary):
    for n, cnf in ((1, []), (1, [(1,), (-1,)]), (2, [(1, 2)]), (2, [()]), (3, [(1,), (-2, 3)])):
        count = sum(all(any(((x >> (abs(l)-1)) & 1) == (l > 0) for l in c) for c in cnf)
                    for x in range(1 << n))
        (left, right), owners, k = visible_period_sat(n, cnf, factor=1)
        h = len(owners)
        even = [(1 << h) ^ (1 << (h + i)) for i in range(1, k)]
        copy = [sum(1 << i for i,v in enumerate(owners) if v == j) for j in range(n)]
        for table, expected in ((left, even), (right, even + copy)):
            actual = echelon(periods(table))
            assert len(actual) == len(expected) and all(reduce_vector(actual, v) == 0 for v in expected)
            assert all(reduce_vector(actual, 1 << i) != 0 for i in range(h + k))
            stats["individual coordinates proved essential by complete period bases"] += h + k
        result = solve(left, right)
        assert result.dimension == h + 1 - n and result.count == count << (k-1)
        assert (result.witness is not None) == bool(count)
        if count:
            assert runs(left, result.witness) and runs(right, result.witness)
        (left, right), owners, k = visible_period_sat(n, cnf)
        assert 100 * (k - 1) == 99 * len(left)
        if binary:
            size, clauses = trace_cnf((left, right))
            assert sat(binary, size, clauses) == bool(count)
            stats["SAT checks with known 99-percent period dimension"] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cadical")
    args = parser.parse_args()
    rng = random.Random(261206)
    stats = Counter()
    for n in range(7):
        for _ in range(38):
            check_pair(random_table(n, 3, rng), random_table(n, rng.randint(1, 5), rng), stats)
    # Exhaust binary-input transition tables on two states for one coordinate on both sides.
    maps = list(product(range(2), repeat=2))
    tables = [[(0, cols)] for cols in product(maps, repeat=2)]
    for left, right in product(tables, repeat=2):
        check_pair(left, right, stats)
    for n in range(1, 8):
        for _ in range(50):
            flats = [Flat(rng.randrange(1 << n), tuple(echelon(rng.randrange(1 << n)
                          for _ in range(rng.randrange(n + 1))).values())) for _ in range(2)]
            assert points(intersect(*flats)) == points(flats[0]) & points(flats[1])
            high = Flat(rng.randrange(1 << n), flats[0].basis)
            assert points(glue(flats[0], high, 1 << n)) == points(flats[0]) | {x ^ (1 << n) for x in points(high)}
            stats["affine intersection and slice reconstructions"] += 1
    for k in (2, 3, 5, 12, 24):
        n = 2 * k
        left = matched_difference([(2*i, 2*i+1) for i in range(k)])
        right = matched_difference([(2*i+1, (2*i+2) % n) for i in range(k)])
        assert len(serialized((left, right))) == 2*n.bit_length()+1 + 2*n*(n.bit_length()+12)
        r = solve(left, right)
        assert r.dimension == 1 and r.count == (1 << n) - 2*(1 << k) + 2
        assert runs(left, r.witness) and runs(right, r.witness)
        stats["nonlinear alternating cycles"] += 1
    for n in (3, 7, 16, 40):
        left, right = except_point(n, 0, False), except_point(n, (1 << n) - 1, True)
        r = solve(left, right)
        assert r.method == "orbits" and r.dimension == n and r.count == (1 << n)-2
        assert runs(left, r.witness) and runs(right, r.witness)
        stats["full-dimension sparse complements"] += 1
    guarded_checks(rng, stats, args.cadical)
    gap_checks(stats)
    sign_checks(rng, stats)
    visible_checks(stats, args.cadical)
    for k, v in sorted(stats.items()):
        print(f"{k}: {v}")


if __name__ == "__main__":
    main()
