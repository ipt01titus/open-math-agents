"""Check the isolation probability and classify raw scans as zero, one or multiple."""

import argparse
import random
import subprocess
from collections import Counter

from scan_permutation_text import runs, serialized
from scan_rows_to_3sat import clause_at, clause_count, variable_count
from scan_unique_isolation import blind_counterexample, compile_isolated, isolation_round


def parity(x):
    return bin(x).count("1") % 2


def hash_distributions():
    checks = 0
    for n in range(1, 4):
        size = 1 << n
        all_points = (1 << size) - 1
        singles = [sum(1 << x for x in range(size) if parity(mask & x) == bit)
                   for mask in range(size) for bit in (0, 1)]
        dist = Counter({all_points: 1})
        for k in range(1, n + 2):
            following = Counter()
            for old, weight in dist.items():
                for single in singles:
                    following[old & single] += weight
            dist = following
            total = sum(dist.values())
            assert total == (2 * size) ** k
            for solutions in range(1, all_points + 1):
                count = bin(solutions).count("1")
                if 2 * count <= 2**k <= 4 * count:
                    isolated = sum(weight for subset, weight in dist.items()
                                   if bin(solutions & subset).count("1") == 1)
                    assert 8 * isolated >= total
                    checks += 1
    return checks


def projected_sat_count(binary, tables):
    rows = len(tables[0])
    def at(side, i):
        return tables[side][i]
    clauses = [clause_at(rows, at, (0, 0), ((0,), (0,)), j) for j in range(clause_count(rows))]
    for count in range(2):
        data = [f"p cnf {variable_count(rows)} {len(clauses)}"]
        data.extend(" ".join(map(str, clause)) + " 0" for clause in clauses)
        out = subprocess.run([binary, "-q"], input="\n".join(data) + "\n",
                             text=True, capture_output=True, check=False)
        if out.returncode == 20:
            return count
        assert out.returncode == 10, out.stderr
        model = {abs(v): v for line in out.stdout.splitlines() if line.startswith("v ")
                 for v in map(int, line.split()[1:]) if v}
        clauses.append(tuple(-model[j] for j in range(1, rows + 1)))
    return 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cadical")
    args = parser.parse_args()
    rng = random.Random(1328178)
    stats = Counter()
    for n in range(1, 6):
        for trial in range(24):
            clauses = [tuple(rng.choice((-1, 1)) * rng.randint(1, n) for _ in range(rng.randint(1, 3)))
                       for _ in range(trial % 5)]
            if trial % 11 == 3:
                clauses.append(())
            rows = [(rng.getrandbits(n), rng.getrandbits(1)) for _ in range(trial % (n + 2))]
            tables, labels = compile_isolated(n, clauses, rows)
            serialized(tables)
            count = 0
            for x in range(1 << n):
                ok = all(any(((x >> (abs(lit) - 1)) & 1) == (lit > 0) for lit in c) for c in clauses)
                ok &= all(parity(x & mask) == bit for mask, bit in rows)
                word = sum(((x >> i) & 1) << j for j, i in enumerate(labels))
                assert runs(tables[1], word)
                assert runs(tables[0], word) == ok
                count += ok
                stats["assignment and projected-word comparisons"] += 1
            if len(labels) <= 12:
                observed = sum(all(runs(table, w) for table in tables) for w in range(1 << len(labels)))
                assert observed == count
                stats["exact unrestricted word counts"] += 1
            if args.cadical:
                assert projected_sat_count(args.cadical, tables) == min(count, 2)
                stats["SAT zero/one/many classifications"] += 1
        assert len(list(isolation_round(n, [(1,)], rng))) == n + 1
    for n in range(1, 7):
        size = 1 << n
        for t in range(size):
            masks = [rng.getrandbits(size) for _ in range(t)]
            tests = [lambda x, mask=mask: (mask >> x) & 1 for mask in masks]
            support, cnf = blind_counterexample(n, tests)
            assert all(parity(support & mask) == 0 for mask in masks)
            assert support > 0 and support.bit_length() <= t + 1
            found = sum(1 << x for x in range(size)
                        if all(any(((x >> (abs(lit) - 1)) & 1) == (lit > 0) for lit in c) for c in cnf))
            assert found == support
            assert sum(map(len, cnf)) <= n + 2 * (t + 1) * t.bit_length()
            stats["blind-list counterexamples as CNFs"] += 1
    stats["good-scale isolation distributions"] = hash_distributions()
    for key, value in sorted(stats.items()):
        print(f"{key}: {value}")


if __name__ == "__main__":
    main()
