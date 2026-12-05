"""Cross-check local indexing, routing certificates, actual scans and memory consistency."""

from array import array
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path
from random import Random
import shutil
import subprocess
import tempfile
from scan_local_sat import LocalScanPair, ARITY, PORTS, ID, MARK, END
from scan_rows_to_3sat import clause_at, clause_count, variable_count

rng = Random(48881)


def cadical(clauses, nvars):
    binary = shutil.which("cadical")
    if not binary:
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        binary = str(Path(prefix) / "bin" / "cadical")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.cnf"
        with path.open("w") as f:
            print("p cnf", nvars, len(clauses), file=f)
            for c in clauses:
                print(*c, 0, file=f)
        run = subprocess.run(
            [binary, "-q", str(path)], stdout=subprocess.PIPE, timeout=60
        )
        assert run.returncode in (10, 20), run.stdout.decode()[-1500:]
        return run.returncode == 10


def decode_scans(pair, witness):
    # Test-only caching. The bit-query algorithm itself has no global cache.
    pair.clause = lru_cache(None)(pair.clause)
    owner = array("i", [-1]) * pair.m
    seen = bytearray(pair.m)
    group = 0
    group_value = [0] + [bit for tile in witness for bit in tile]
    state_b = state_b_with_error = 1
    for i in range(pair.m):
        coord, cols = pair.row(1, i)
        assert not seen[coord]
        seen[coord] = 1
        if cols == (ID, ID):
            continue
        if cols == ((0, 1, 1), (0, 2, 2)):
            group += 1
        else:
            assert cols in (((0, 1, 0), (0, 0, 2)), ((0, 1, 0), (0, 0, 1)))
        owner[coord] = group
        bit = group_value[group]
        state_b = cols[bit][state_b]
        state_b_with_error = cols[bit ^ (i == 0)][state_b_with_error]
    assert all(seen) and state_b == 1 and state_b_with_error == 0
    state_a = 1
    seen = bytearray(pair.m)
    formula = []
    clause = []
    for i in range(pair.m):
        coord, cols = pair.row(0, i)
        assert not seen[coord]
        seen[coord] = 1
        bit = group_value[owner[coord]] if owner[coord] != -1 else 0
        state_a = cols[bit][state_a]
        if cols == (END, END):
            assert len(clause) == ARITY
            formula.append(clause)
            clause = []
        elif cols != (ID, ID):
            assert cols in ((ID, MARK), (MARK, ID)) and owner[coord] > 0
            clause.append(owner[coord] * (1 if cols[1] == MARK else -1))
    assert not clause and all(seen)
    return formula, group, state_a == 1


def input_formula(formula):
    v = max(
        1,
        max(
            (abs(literal) - 1 for c in formula for literal in c), default=0
        ).bit_length(),
    )
    return LocalScanPair(
        len(formula), v, lambda i, j: (abs(formula[i][j]) - 1, int(formula[i][j] > 0))
    )


def satisfies(formula, values):
    return all(
        any(values[abs(literal) - 1] == (literal > 0) for literal in c) for c in formula
    )


def validate_witness(pair, formula, values):
    tile = pair.extension(values)

    def holds(b, c):
        return any(tile[pair.neighbor(b, p)][h] == sgn for p, h, sgn in c)

    assert all(
        holds(b, c) for b in range(pair.blocks) for c in pair.clauses_at(b)
    ) == satisfies(formula, values)


def decode_number(read, pos, n):
    value = 0
    for i in range(n):
        value = 2 * value + read(pos + i)
    return value


# Empty formula, singletons, contradictions, a real 3-clause, opposite orders, duplicates.
cases = [
    [],
    [(1, 1, 1)],
    [(-1, -1, -1)],
    [(1, 1, 1), (-1, -1, -1)],
    [(1, -2, 3), (-1, 2, -3)],
    [(1, 2, 2), (-2, -1, -1)],
    [(1, 1, 1), (1, -1, 1)],
]
cases += [
    [(a, b, b) for a, b in product((1, -1), (2, -2))],
    [(1, 1, 1), (-1, 2, 2), (-2, -2, -2)],
    [(a, b, c) for a, b, c in product((1, -1), (2, -2), (3, -3))],
]
for _ in range(9):
    cases.append(
        [tuple(rng.choice((-2, -1, 1, 2)) for _ in range(3)) for _ in range(2)]
    )
yes = no = assigns = rows = fixed_routes = 0
for formula in cases:
    pair = input_formula(formula)
    assert all(
        pair.neighbor(pair.neighbor(b, p), p, True) == b
        for b in range(pair.blocks)
        for p in range(PORTS)
    )
    names = sorted({abs(literal) - 1 for c in formula for literal in c})
    expected = False
    witness_values = {}
    for bits in product((False, True), repeat=len(names)):
        values = dict(zip(names, bits))
        if satisfies(formula, values):
            expected = True
            witness_values = values
        validate_witness(pair, formula, values)
        assigns += 1
    flat, num, accepted = decode_scans(pair, pair.extension(witness_values))
    assert accepted == expected
    if len(formula) > 2:
        # The routing of keys is independent of every truth value. Fix one legal
        # sorting route for the larger tests to avoid searching equivalent routes.
        # All truth values remain free. The small cases exercise unrestricted SAT.
        reference = pair.extension({})
        for stage in range(1, pair.stages):
            gap, _ = pair.schedule(stage)
            for lane in range(pair.lanes):
                if lane & gap:
                    continue
                block = stage * pair.lanes + lane
                field = pair.v + 1
                variable = 1 + block * pair.fields + field
                flat.append([variable if reference[block][field] else -variable])
        fixed_routes += 1
    assert cadical(flat, num) == expected, formula
    yes += expected
    no += not expected
    rows += 2 * pair.m
    assert decode_number(pair.bit_at, pair.w + 1, pair.w) == pair.m
    for side in range(2):
        for i in (0, pair.m - 1, *[rng.randrange(pair.m) for _ in range(6)]):
            start = 2 * pair.w + 1 + (side * pair.m + i) * (pair.w + 12)
            q, cols = pair.row(side, i)
            assert decode_number(pair.bit_at, start, pair.w) == q
            for b in range(2):
                for s in range(3):
                    assert (
                        decode_number(pair.bit_at, start + pair.w + 2 * (3 * b + s), 2)
                        == cols[b][s]
                    )
    pair.clause.cache_clear()

# For 4 lanes enumerate arbitrary switch settings, not just comparator-sorted witnesses.
pair = input_formula([(1, -1, 1)])
routes = 0
for keys in product(range(2), repeat=4):
    for payload in product(range(2), repeat=4):
        inp = list(zip(keys, payload))
        consistent = all(
            x == y or u != v for i, (u, x) in enumerate(inp) for v, y in inp[:i]
        )
        found = False
        for settings in product((0, 1), repeat=6):
            out = inp.copy()
            at = 0
            for stage in range(1, 4):
                gap, _ = pair.schedule(stage)
                for j in range(4):
                    if j & gap:
                        continue
                    if settings[at]:
                        out[j], out[j ^ gap] = out[j ^ gap], out[j]
                    at += 1
            ok = all(u < v or (u, x) == (v, y) for (u, x), (v, y) in zip(out, out[1:]))
            found |= ok
            routes += 1
        assert found == consistent

traces = 0
for length in range(5):
    events = tuple(product(range(2), repeat=3))
    for xs in product(events, repeat=length):
        mem = [0, 0]
        chron = True
        for key, rd, wr in xs:
            chron &= rd == mem[key]
            mem[key] = wr
        prev = None
        adj = True
        for i, (key, rd, wr) in sorted(enumerate(xs), key=lambda p: (p[1][0], p[0])):
            adj &= rd == (prev[1] if prev and prev[0] == key else 0)
            prev = (key, wr)
        assert adj == chron
        traces += 1

# Very large size, no allocation proportional to formula length or scan size.
queries = 0


def virtual(c, j):
    global queries
    queries += 1
    return ((13 * c + j) % 2**34, (c + j) % 2)


huge = LocalScanPair(2**32, 34, virtual)
for s in (0, 1):
    for i in [0, huge.m - 1] + [rng.randrange(huge.m) for _ in range(300)]:
        coord, cols = huge.row(s, i)
        assert coord < huge.m and all(0 <= q < 3 for col in cols for q in col)
print(
    f"{len(cases)} actual scan pairs ({yes} SAT, {no} UNSAT), {rows:,} scanned rows, "
    f"{assigns} source assignments, {routes:,} arbitrary routes, {traces:,} memory traces."
)
print(
    f"Of these, {len(cases) - fixed_routes} had unrestricted switch choices and {fixed_routes} fixed only key-sorting switches."
)
print(
    f"Virtual input: 2^32 clauses; {huge.m.bit_length()}-bit scan coordinate; "
    f"604 addressed rows; {queries} source-record queries."
)

# Reverse encoding. Pin each word and, when it accepts, forbid its complete state trace.
# A second satisfiable trace would contradict the uniqueness claim.
pinned = blocked = reverse_pairs = 0
for m in range(5):
    for _ in range(4):
        scans = []
        starts = []
        finals = []
        for side in range(2):
            order = list(range(m))
            rng.shuffle(order)
            scans.append(
                [
                    (
                        i,
                        tuple(
                            tuple(rng.randrange(3) for _ in range(3)) for _ in range(2)
                        ),
                    )
                    for i in order
                ]
            )
            starts.append(rng.randrange(3))
            finals.append({q for q in range(3) if rng.getrandbits(1)})

        def row(side, index):
            return scans[side][index]

        cnf = [clause_at(m, row, starts, finals, i) for i in range(clause_count(m))]
        assert all(
            len(c) == 3 and all(1 <= abs(literal) <= variable_count(m) for literal in c)
            for c in cnf
        )
        exists = False
        for word in product((0, 1), repeat=m):
            pins = [(i + 1 if bit else -(i + 1),) for i, bit in enumerate(word)]
            blocking = []
            accepts = True
            for side in range(2):
                q = starts[side]
                for i in range(m + 1):
                    blocking.append(-(1 + m + 3 * (side * (m + 1) + i) + q))
                    if i < m:
                        coord, cols = row(side, i)
                        q = cols[word[coord]][q]
                accepts &= q in finals[side]
            assert cadical(cnf + pins, variable_count(m)) == accepts
            if accepts:
                assert not cadical(cnf + pins + [blocking], variable_count(m))
                blocked += 1
            exists |= accepts
            pinned += 1
        assert cadical(cnf, variable_count(m)) == exists
        reverse_pairs += 1
print(
    f"Reverse encoding: {reverse_pairs} pairs, {pinned} pinned words, "
    f"{blocked} accepting words with the unique extension blocked and rechecked UNSAT."
)


# Only the second address permutation varies here. Check all valid orders through
# eight rows and all disjoint sensitivity pairs through 128 rows.
def parity(i):
    return bin(i).count("1") % 2


checked_orders = checked_edges = 0
for k in range(1, 8):
    size = 2**k
    identity = tuple(range(size))
    colors = tuple(parity(i) for i in identity)
    even = [i for i in identity if not colors[i]]
    assert len(even) * k == size * k // 2
    if k <= 3:
        for order in permutations(identity):
            # The first scan forces word[i]=colors[i]. Apply the second
            # scan's full transition table to the resulting candidate.
            state = 1
            for i, request in enumerate(order):
                columns = (
                    ((0, 1, 1), (0, 0, 0)) if colors[i] == 0 else ((0, 0, 0), (0, 1, 1))
                )
                state = columns[colors[request]][state]
            assert (state == 1) == all(colors[order[i]] == 0 for i in even)
            checked_orders += 1
    occupied = set()
    for row in even:
        for d in range(k):
            other = row ^ (1 << d)
            order = list(identity)
            order[row], order[other] = order[other], order[row]
            assert not all(colors[order[i]] == colors[i] for i in identity)
            changes = {
                (i, j) for i in identity for j in range(k) if ((order[i] ^ i) >> j) & 1
            }
            assert changes == {(row, d), (other, d)} and occupied.isdisjoint(changes)
            occupied.update(changes)
            checked_edges += 1
    assert len(occupied) == size * k

print(
    f"Parity scan template: {checked_orders:,} permutations, {checked_edges:,} neighboring swaps."
)
