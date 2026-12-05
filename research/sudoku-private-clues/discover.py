"""Look for tighter rational weights on the certified one-cell degree inequalities."""

from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import argparse
import base64
import gzip
import json

from verify import INTERVALS, ROOT, tuple_key
from flow import System


def discover(work, interval, output):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    packed = b"".join((ROOT / "dual.b85").read_bytes().split())
    certificates = json.loads(gzip.decompress(base64.b85decode(packed)))
    index = INTERVALS.index(interval)
    active = {tuple_key(row) for row, n in certificates[index]}
    candidates = defaultdict(set)
    for row in active:
        if row[0] not in ("tail", "loss", "degree"):
            continue
        if row[0] == "degree" and row[-2] != 1:
            continue
        state, position = row[1:3]
        if state[0] != "p":
            continue
        slopes = candidates[state, position]
        if row[0] == "tail":
            slopes.add(row[-2:])
        for shift in range(10):
            for subtract in range(22):
                slopes.add((shift, subtract))

    system = System(work, interval, active, candidates)
    keys = [v for v, cap in system.caps.items() if cap]
    columns = {v: i for i, v in enumerate(keys)}
    scale = max(float(cap) for v, cap in system.caps.items() if v[0] == "y")
    costs = [-float(system.caps[v]) * system.objective.get(v, 0) / scale for v in keys]
    row_ids, col_ids, data, rhs, factors = [], [], [], [], []
    for r, (terms, bound) in enumerate(system.rows.values()):
        entries = [(columns[v], float(m) * float(system.caps[v])) for v, m in terms.items()]
        factor = max(abs(n) for _, n in entries)
        factors.append(factor)
        rhs.append(float(bound) / factor)
        for col, n in entries:
            row_ids.append(r)
            col_ids.append(col)
            data.append(n / factor)
    matrix = coo_matrix((data, (row_ids, col_ids)), shape=(len(rhs), len(keys))).tocsr()
    solution = linprog(np.array(costs), A_ub=matrix, b_ub=rhs, bounds=(0, 1), method="highs")
    if not solution.success:
        raise RuntimeError(solution.message)

    cost = Fraction()
    covered = defaultdict(Fraction)
    record = []
    for (row, (terms, bound)), m, factor in zip(
        system.rows.items(), solution.ineqlin.marginals, factors
    ):
        numerator = max(0, round(-m * scale / factor * 10**13))
        if not numerator:
            continue
        weight = Fraction(numerator, 10**13)
        cost += weight * bound
        for v, coef in terms.items():
            covered[v] += weight * coef
        record.append([row, numerator])
    for v, cap in system.caps.items():
        cost += cap * max(0, system.objective.get(v, 0) - covered[v])
    output.write_text(json.dumps(record, separators=(",", ":")) + "\n")
    print("certified", *interval, cost.numerator // cost.denominator)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("low", type=int)
    parser.add_argument("high", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    discover(args.work, (args.low, args.high), args.output)
