"""Exhaustive mixed-input checks; --cadical verifies full existential trace CNFs."""

import argparse
from itertools import combinations, permutations
from random import Random
import subprocess

from scan_permutation_text import (
    compare_segments,
    cut_interval,
    runs,
    serialized,
    table,
    verify_marks,
    witness,
)
from scan_read_overlap import (
    Program,
    cover_scans,
    debruijn,
    refine,
    syntactic_read_once,
    two_factors,
    twice_program,
)
from scan_rows_to_3sat import clause_at, clause_count, variable_count


def sat(binary, scans):
    m = len(scans[0])

    def row(side, i):
        return scans[side][i]

    clauses = (clause_at(m, row, (0, 0), ({0}, {0}), k) for k in range(clause_count(m)))
    lines = ["p cnf %s %s" % (variable_count(m), clause_count(m))]
    lines.extend(" ".join(map(str, (*c, 0))) for c in clauses)
    out = subprocess.run(
        [binary, "-q"],
        input="\n".join(lines) + "\n",
        text=True,
        capture_output=True,
        timeout=60,
    )
    if out.returncode not in (10, 20):
        raise RuntimeError(out.stderr)
    return out.returncode == 10


def test_permutations(binary):
    positive = negative = exhaustive = splices = 0
    for m in range(1, 5):
        perms = list(permutations(range(m)))
        both = {p: (table(p), table(p, True)) for p in perms}
        diagonal = {p: serialized(pair) for p, pair in both.items()}
        for p in perms:
            for q in perms:
                scans = both[p][0], both[q][1]
                raw = serialized(scans)
                w = witness(p, q)
                assert (w is not None) == (p != q)
                if w is not None:
                    assert all(runs(s, w) for s in scans)
                if m <= 3:
                    actual = any(
                        runs(scans[0], x) and runs(scans[1], x)
                        for x in range(1 << (4 * m))
                    )
                    assert actual == (p != q)
                    exhaustive += 1
                if binary:
                    assert sat(binary, scans) == (p != q)
                cuts = cut_interval(m)
                for c in cuts:
                    assert diagonal[p][:c] + diagonal[q][c:] == raw
                    splices += 1
                width = (4 * m).bit_length()
                header = 2 * width + 1
                middle = (len(raw) + header) // 2
                diff = next(
                    (
                        k
                        for k in range(middle - header - 12)
                        if raw[header + k] != raw[middle + k]
                    ),
                    None,
                )
                assert (diff is not None) == (p != q)
                if diff is not None:
                    assert verify_marks(
                        raw, header, middle, header + diff, middle + diff
                    )
                    assert not verify_marks(
                        raw, header, middle + 1, header + diff, middle + diff
                    )
                assert not verify_marks(raw, header, middle, middle - 1, len(raw) - 1)
                positive += p != q
                negative += p == q
    print(
        f"permutation descriptions: {positive} yes, {negative} no, {exhaustive} independently decided by word search, {splices} mixed-cut reconstructions"
    )


def head_run(p, q):
    # Fixed control on a geometry-only track marking the inspected address fields.
    # The marked track depends just on length, and is identical across all mixed inputs.
    m = len(p)
    raw = serialized((table(p), table(q, True)))
    width = (4 * m).bit_length()
    header = 2 * width + 1
    row_size = width + 12
    control = "seek"
    tape = ["."] * len(raw) + ["end"]
    for side in range(2):
        for i in range(m):
            base = header + (side * 4 * m + 2 * i + 1) * row_size
            for j in range(width):
                tape[base + j] = ("A" if side == 0 else "B") + raw[base + j]
    cuts = cut_interval(m)
    transcripts = [[] for _ in cuts]
    steps = 0
    pos = 0
    while True:
        cell = tape[pos]
        if control == "seek":
            if cell == "end":
                result = False
                break
            if cell.startswith("A"):
                tape[pos] = "."
                control = "copy" + cell[-1]
            direction = 1
        elif control.startswith("copy"):
            if cell.startswith("B"):
                if cell[-1] != control[-1]:
                    result = True
                    break
                tape[pos] = "."
                control = "return"
                direction = -1
            else:
                direction = 1
        elif control == "return":
            if pos == 0:  # permanent left end marker
                control = "seek"
                direction = 1
            else:
                direction = -1
        else:
            raise AssertionError(control)
        boundary = pos + int(direction == 1)
        if boundary in cuts:
            transcripts[boundary - cuts.start].append(control)
        pos += direction
        steps += 1
    assert sum(map(len, transcripts)) <= steps
    return result, transcripts, steps


def test_crossings():
    runs_count = 0
    for n in range(1, 5):
        perms = list(permutations(range(n)))
        transcripts = [set() for _ in cut_interval(n)]
        for p in perms:
            result, codes, _ = head_run(p, p)
            assert not result
            for seen, code in zip(transcripts, codes):
                assert tuple(code) not in seen
                seen.add(tuple(code))
            runs_count += 1
            q = p[1:] + p[:1]
            result, _, _ = head_run(p, q)
            assert result == (p != q)
            runs_count += 1
    print(
        "marked one-head simulations",
        runs_count,
        "including distinct rejecting transcripts at every tested boundary",
    )


def test_graphs(binary):
    count = trials = sats = 0
    for n in range(5):
        candidate = list(combinations(range(n), 2))
        for mask in range(1 << len(candidate)):
            edges = [e for i, e in enumerate(candidate) if mask & (1 << i)]
            scans, fields = cover_scans(n, edges, [0] * n)
            all_zero = serialized(scans)
            w = max(1, len(scans[0]).bit_length())
            changes = {}
            for v, (j, b, s) in fields.items():
                changes[v] = (
                    2 * w + 1 + (len(scans[0]) + j) * (w + 12) + w + 2 * (3 * b + s)
                )
            assert len(set(changes.values())) == len(changes)
            factors = two_factors(n, edges)
            assert sorted(factors[0] + factors[1]) == sorted(edges)
            prog, root = twice_program(factors)
            opt, optroot, overlap = refine(prog, root)
            assert syntactic_read_once(opt, optroot)
            assert len(opt.nodes) <= 5 * len(prog.nodes) * (1 << overlap)
            for x in range(1 << n):
                expected = all((x >> u | x >> v) & 1 for u, v in edges)
                mixed, _ = cover_scans(n, edges, [(x >> i) & 1 for i in range(n)])
                raw = serialized(mixed)
                assert {i for i, (a, b) in enumerate(zip(all_zero, raw)) if a != b} == {
                    p for v, p in changes.items() if x & (1 << v)
                }
                selected = sum(
                    ((x >> v) & 1) << i
                    for i, v in enumerate(v for edge in edges for v in edge)
                )
                assert all(runs(side, selected) for side in mixed) == bool(expected)
                answer, path = prog.trace(root, x)
                assert all(path.count(v) <= 2 for v in path) and answer == bool(
                    expected
                )
                result, reads = opt.trace(optroot, x)
                assert result == answer and len(set(reads)) == len(reads)
                if binary:
                    assert sat(binary, mixed) == bool(expected)
                    sats += 1
                trials += 1
            count += 1
    print(
        f"graph inputs: {count} graphs, {trials} descriptions, {sats} unrestricted SAT comparisons"
    )


def test_refinement():
    rng = Random(5665)
    cases = assignments = 0
    for n in range(1, 10):
        for _ in range(90):
            p = Program()
            root = 1
            for j in range(rng.randrange(2, 31)):
                root = p.test(
                    rng.randrange(n), rng.randrange(j + 2), rng.randrange(j + 2)
                )
            r, z, b = refine(p, root)
            assert syntactic_read_once(r, z)
            assert len(r.nodes) <= 5 * len(p.nodes) * (1 << b)
            for x in range(1 << n):
                assert r.trace(z, x)[0] == p.trace(root, x)[0]
                assignments += 1
            cases += 1
    # Deep repetition with tiny overlap must not depend on Python's call stack.
    deep = Program()
    end = 1
    for _ in range(2500):
        end = deep.test(0, 0, end)
    r, z, b = refine(deep, end)
    assert b == 1 and syntactic_read_once(r, z)
    assert [r.trace(z, x)[0] for x in (0, 1)] == [0, 1]
    for k in range(2, 8):
        edges, _ = debruijn(k)
        prog, root = twice_program(two_factors(1 << k, sorted(edges)))
        for _ in range(30):
            x = rng.getrandbits(1 << k)
            val, path = prog.trace(root, x)
            assert val == all((x >> u | x >> v) & 1 for u, v in edges)
            assert all(path.count(v) <= 2 for v in path)
    print(
        f"arbitrary query DAGs: {cases}, {assignments} assignments, exact verdict and syntactic read-once checked"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--cadical")
    args = p.parse_args()
    for a in range(65):
        for b in range(65):
            ok, sweeps = compare_segments("0" * (a + b), (0, a), (a, a + b))
            assert ok == (a == b) and sweeps <= max(1, max(a, b).bit_length())
    print("sweep-and-halve length checks", 65**2)
    test_permutations(args.cadical)
    test_crossings()
    test_graphs(args.cadical)
    test_refinement()
