"""Recompute the finite certificate. Needs Python 3.10+ and a C++20 compiler."""

import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from fractions import Fraction
from collections import defaultdict
import gzip
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "sudoku-box-operators"
from axis_counts import make as make_scores
from flow import System
from moments import make as make_norms
from loss_counts import make as make_losses
from populations import make as make_populations

POLICIES = ("plain", "central", "middle", "dense", "pair-central", "pair-middle", "pair-dense")
INTERVALS = ((0, 81), (23, 30), (30, 30), (21, 22), (31, 50))


def tuple_key(x):
    return tuple(map(tuple_key, x)) if isinstance(x, list) else x


def check_pair_kernel():
    """Check all four flag states and the expanded two-clue quadratic form."""
    signs = (1, -1, -1, 1)
    bits = [(1, i & 1, (i >> 1) & 1, int(i == 3)) for i in range(4)]
    for q in range(4, 81, 2):
        denominator = 100
        step = ((denominator, -q), (-q, denominator))

        def transform(v):
            return [
                sum(step[i & 1][j & 1] * step[i >> 1][j >> 1] * v[j] for j in range(4))
                for i in range(4)
            ]

        transformed = [transform(v) for v in bits]
        norm = (denominator**2 - q * q) ** 2
        for i, u in enumerate(transformed):
            for j, v in enumerate(transformed):
                assert sum(s * a * b for s, a, b in zip(signs, u, v)) == norm * int((i & j) == 0)
        # Basis vectors and their pairwise sums determine a quadratic form.
        for i in range(4):
            for j in range(i, 4):
                v = [int(k == i) + int(k == j) for k in range(4)]
                g, a, b, c = v
                t = denominator**2 + q * q
                expanded = t * t * (g * g + a * a + b * b + c * c) - 4 * q * denominator * t * (
                    a + b
                ) * (g + c)
                expanded += 8 * q * q * denominator**2 * (g * c + a * b)
                assert expanded == sum(x * x for x in transform(v))


def replay(work):
    check_pair_kernel()
    data = gzip.decompress(base64.b85decode(b"".join((ROOT / "dual.b85").read_bytes().split())))
    duals = json.loads(data)
    assert len(duals) == len(INTERVALS)
    lines = []
    for interval, entries in zip(INTERVALS, duals):
        wanted = {tuple_key(row) for row, n in entries}
        extra = defaultdict(set)
        for row in wanted:
            if row[0] == "tail":
                _, state, position, shift, subtract = row
                extra[state, position].add((shift, subtract))
        system = System(work, interval, wanted, extra)
        covered = defaultdict(Fraction)
        cost = Fraction()
        seen = set()
        for row, numerator in entries:
            row = tuple_key(row)
            assert type(numerator) is int and numerator > 0 and row not in seen
            seen.add(row)
            terms, rhs = system.rows[row]
            weight = Fraction(numerator, 10**13)
            cost += weight * rhs
            for key, coefficient in terms.items():
                covered[key] += weight * coefficient
        for key, cap in system.caps.items():
            assert cap >= 0
            cost += cap * max(0, system.objective.get(key, 0) - covered[key])
        lines.append("certified %d %d %d\n" % (*interval, cost.numerator // cost.denominator))
        del system
    result = "".join(lines)
    print(result, end="", flush=True)
    if result != (ROOT / "expected.txt").read_text():
        raise ValueError("certified bounds changed")


def regenerate(work, jobs):
    previous = importlib.util.spec_from_file_location("previous_verify", OLD / "verify.py")
    module = importlib.util.module_from_spec(previous)
    previous.loader.exec_module(module)
    module.verify(work)

    def run(*cmd):
        subprocess.run(cmd, cwd=work, check=True)

    def compile_program(pair):
        name, out = pair
        options = ["-fopenmp"] if name in ("score", "loss") else []
        run(
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            *options,
            ROOT / (name + ".cpp"),
            "-o",
            out,
        )

    with ThreadPoolExecutor(max_workers=min(jobs, 2)) as pool:
        list(
            pool.map(
                compile_program,
                [
                    (s, "pc-" + s)
                    for s in ("removable", "score", "loss", "flaggram", "fusion", "direct")
                ],
            )
        )
    run("./pc-removable", "bands.txt", "removable.txt")
    make_populations(work, work / "private.txt")
    os.environ["OMP_NUM_THREADS"] = str(jobs)
    run("./pc-loss", "bands.txt", "loss.txt")
    make_losses(work, work / "losscounts.txt")
    run("./pc-score", "bands.txt", "score.txt")
    make_scores(work, work / "scorecounts.txt")
    bands = (work / "bands.txt").read_text().splitlines(keepends=True)

    def part(i):
        # Contiguous chunks keep the same catalogue order at every worker count.
        path = work / f"part-{i}.bands"
        path.write_text("".join(bands[i * len(bands) // jobs : (i + 1) * len(bands) // jobs]))
        run("./pc-flaggram", path.name, f"part-{i}.mom")

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(part, range(jobs)))
    with (work / "pairmom.txt").open("wb") as out:
        for i in range(jobs):
            with (work / f"part-{i}.mom").open("rb") as src:
                shutil.copyfileobj(src, out)
    run("./pc-direct", "bands.txt", "pairmom.txt", "score.txt", "removable.txt")
    (work / "ordered").mkdir(exist_ok=True)
    previous = "-"
    for policy in POLICIES:
        scale = 1 if policy == "plain" else 4 if policy.startswith("pair-") else 2
        make_norms(work / "pairmom.txt", work / "local-moment-bounds.txt", policy, scale)
        run(
            "./pc-fusion",
            "bands.txt",
            "box.txt",
            "triples.txt",
            "local-moment-bounds.txt",
            "norms.txt",
            "ordered/" + policy + ".joint",
            str(scale),
            previous,
            "ordered/" + policy + ".matrices",
        )
        if previous != "-":
            (work / previous).unlink()
        previous = "ordered/" + policy + ".matrices"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, help="retain all generated intermediate tables here")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    parser.add_argument(
        "--replay", action="store_true", help="check only the dual on previously generated tables"
    )
    args = parser.parse_args()
    if args.replay and not args.work:
        parser.error("--replay requires --work with generated tables")
    with nullcontext(args.work) if args.work else TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        work.mkdir(parents=True, exist_ok=True)
        if not args.replay:
            regenerate(work, args.jobs)
        replay(work)
