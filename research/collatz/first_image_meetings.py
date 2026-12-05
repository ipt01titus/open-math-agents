"""Reproduce the unrestricted first meetings and the digit certificates."""

import argparse
import csv
from collections import Counter
from math import comb
from pathlib import Path


def step(n):
    return 3 * n + 1 if n % 2 else n // 2


def first_meetings(limit, residuals):
    # All forward values from 1, including its entire eventual cycle.
    origins = {1: 1, 4: 1, 2: 1}
    record = (0, 0, 0, 0)
    records = []
    results = []
    for n in range(2, limit + 1):
        y = n
        prefix = []
        while y not in origins:
            if len(prefix) >= 10000:
                raise RuntimeError(f"Unfinished orbit at {n}; census incomplete")
            prefix.append(y)
            y = step(y)
        entry = (n, len(prefix), y, origins[y])
        if n in residuals:
            assert entry[1] <= residuals[n]
            results.append(entry)
        if entry[1] > record[1]:
            record = entry
            records = [entry]
        elif entry[1] == record[1]:
            records.append(entry)
        for z in prefix:
            origins[z] = n
    return records, results, len(origins)


def check_record():
    """Exclude any visit by a smaller start to the last pre-meeting state."""
    n = 401_151
    before = n
    for _ in range(270):
        before = step(before)
    assert step(before) == 537_112 == step(179_037)
    assert before not in (1, 2, 4)
    for start in range(3, n):
        y = start
        for _ in range(1000):
            if y < start:
                break
            assert y != before
            y = step(y)
        else:
            raise RuntimeError(f"Unfinished induction step at {start}")


def subprogression(b, modulus):
    """For b odd and modulus even, return residue, modulus, and the two clocks.

    The first clock counts odd pairs and the second counts terminal halvings.
    """
    if b < 1 or b % 2 != 1 or modulus <= 0 or modulus % 2:
        raise ValueError("the progression must have an odd positive base and positive even step")
    u = modulus
    a = 0
    while u % 3 == 0:
        u //= 3
        a += 1
    target = 3 * b + 1
    for j in range(1, 2 * 3**a, 2):
        numerator = (target << j) + 1
        if numerator % 3**(a + 1) == 0:
            break
    else:
        raise AssertionError("ternary alignment failed")
    p = 1
    while 3**p < 3 << (j + p):
        p += 1
    period = 3**max(0, p - a - 1)
    if period == 1:
        q = 0
    else:
        q = -(numerator // 3**(a + 1)) * pow(u << j, -1, period) % period
    return b + modulus * q, modulus * period, p, j


def check_subprogression(b, modulus):
    r, stride, p, j = subprogression(b, modulus)
    for n in (r, r + stride, r + 113 * stride):
        m, rem = divmod(((3 * n + 1) << j) + 1, 3**p)
        x = (m << p) - 1
        assert rem == 0 and 0 < x < n and (n - b) % modulus == 0
        y = x
        for _ in range(2 * p + j):
            y = step(y)
        assert y == 3 * n + 1
    return r, stride, p, j


def lower_at_128():
    length, h, p = 128, 114, 96
    assert (1 << (length - 4 - h)) >= 729
    assert 3**p >= 1 << h and (288 * 6**p) >= 1 << (2 * length)
    return (comb(h, p) + h - 1) // h


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", default=1_000_000, type=int)
    parser.add_argument("--csv", type=Path, help="write the first meeting for each previous residual")
    parser.add_argument("--row", nargs=2, type=int, metavar=("BASE", "MODULUS"))
    args = parser.parse_args()
    if args.limit >= 401_151:
        check_record()
    if args.row:
        print("base, stride, odd pairs, terminal halvings:", check_subprogression(*args.row))
    if args.limit < 2:
        parser.error("limit must be at least two")
    with Path(__file__).with_name("waiting_residuals.csv").open() as f:
        residuals = {int(row["start"]): int(row["first_time"]) for row in csv.DictReader(f)}
    records, rows, distinct = first_meetings(args.limit, residuals)
    print("Maximum-time cases (start, target time, state, least source):", records)
    print("Distinct visited values:", distinct)
    if rows:
        counts = Counter(t for _, t, _, _ in rows)
        print("Residuals, at time 0, at time 1, by time 129, maximum time:",
              len(rows), counts[0], counts[1], sum(c for t, c in counts.items() if t <= 129),
              max(counts))
        print("Last residuals:", [row for row in rows if row[1] == max(counts)])
    if args.csv:
        with args.csv.open("w", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(("start", "first_target_time", "meeting_value", "least_source"))
            writer.writerows(rows)
    print("Certified lower bound for step 256 on the 128-bit exponent interval:", lower_at_128())
