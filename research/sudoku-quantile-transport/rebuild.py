"""Recompute the supplement using the pinned predecessor as input."""

from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
from itertools import groupby
from intersect import intersect, normalize
from query_costs import run as price
from strata import build as stratify

here = Path(__file__).resolve().parent


def run(*args):
    print(Path(str(args[0])).name, *[Path(str(p)).name for p in args[1:]], flush=True)
    subprocess.run(
        list(map(str, args)),
        check=True,
        env={**os.environ, "OPENBLAS_NUM_THREADS": "1"},
    )


def py(path, *args):
    run(sys.executable, "-B", path, *args)


def verify(base, work):
    hashes = json.loads((here / "digests.json").read_text())
    for name, value in hashes.items():
        p = work / name
        with gzip.open(p, "rb") if name.endswith(".gz") else p.open("rb") as f:
            assert hashlib.file_digest(f, "sha256").hexdigest() == value, name
    for lo, hi in [(0, 81), (26, 40)]:
        py(here / "certify.py", base, work, here / "certificates", "--interval", lo, hi)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--geometry-only", action="store_true")
    args = parser.parse_args()
    base, w = args.base.resolve(), args.work.resolve()
    w.mkdir(exist_ok=True, parents=True)
    if args.quick:
        for name in ("exterior.gz", "priced.json", "boolean-lift"):
            shutil.copyfile(here / "tables" / name, w / name)
        verify(base, w)
        return
    old = base / "research/sudoku-shadow-growth"
    last = base / "research/sudoku-chain-threshold"
    band = base / "research/sudoku-bands"
    data = base / "Pruefdaten"
    cat = data / "preceding/bands/preceding/base"
    for src, name, opts in [
        (band / "triples.cpp", "triples", []),
        (old / "condition.cpp", "condition", []),
        (old / "shadow.cpp", "shadow", []),
        (last / "allocations.cpp", "allocations", ["-I", band]),
        (last / "class_tails.cpp", "class_tails", []),
        (here / "class_tails_fine.cpp", "class_tails_fine", ["-I", last]),
        (here / "pair_quantiles.cpp", "pair_quantiles", ["-I", last, "-fopenmp"]),
        (here / "rank_dp.cpp", "rank_dp", ["-I", old, "-fopenmp"]),
        (here / "audit_dp.cpp", "audit_dp", ["-I", old]),
        (here / "boolean_condition.cpp", "group_condition", []),
    ]:
        run("g++", "-std=c++20", "-O3", *opts, src, "-o", w / name)
    py(here / "audit.py")
    run(w / "audit_dp")
    run(w / "triples", w / "fills.txt", w / "triples.txt")
    assert (w / "fills.txt").read_bytes() == (cat / "fills.txt").read_bytes()
    run(w / "allocations", cat / "bands.txt", w / "incidence.txt")
    py(old / "moments.py", data, w)
    py(
        last / "aggregate_masks.py",
        data / "preceding/bands/wide.txt",
        w / "class-masks.txt.gz",
        cat / "fills.txt",
        cat / "good.txt",
        w / "profiles.txt",
    )
    run(
        w / "class_tails",
        cat / "fills.txt",
        cat / "bands.txt",
        data / "compressed.txt",
        data / "blockers.txt",
        w / "incidence.txt",
        w / "profiles.txt",
        w / "triples.txt",
        w / "tails.txt",
    )
    for n, h in json.loads((last / "table-hashes.json").read_text()).items():
        with (w / n).open("rb") as f:
            assert hashlib.file_digest(f, "sha256").hexdigest() == h, n
    run(
        w / "class_tails_fine",
        cat / "fills.txt",
        cat / "bands.txt",
        data / "compressed.txt",
        data / "blockers.txt",
        w / "incidence.txt",
        w / "profiles.txt",
        w / "triples.txt",
        w / "fine-tails.txt",
    )
    with (w / "tails.txt").open() as fo, (w / "fine-tails.txt").open() as fn:
        for a, b in zip(fo, fn, strict=True):
            x = list(map(int, a.split()))
            y = list(map(int, b.split()))
            assert x[:3] == y[:3] and all(
                q <= p for p, q in zip(x[3:], y[3:], strict=True)
            )
    with (w / "profiles.txt").open() as fo, (w / "rf.txt").open("w") as out:
        for line in fo:
            print(*line.split()[:2], file=out)
    norms = stratify(base, w / "triples.txt", w)
    oldnorm = json.loads((w / "normalizers.json").read_text())
    assert [sum(norms[i : i + 8]) for i in range(0, 352, 8)] == oldnorm
    run(
        w / "pair_quantiles",
        cat / "fills.txt",
        cat / "bands.txt",
        w / "triples.txt",
        data / "compressed.txt",
        data / "both.txt",
        data / "blockers.txt",
        w / "rf.txt",
        w / "grouped.txt",
        w / "incidence.txt",
        w / "groupmap.txt",
    )
    with (w / "grouped.txt").open() as fo, (w / "pair_classes.txt").open("w") as out:
        lines = (list(map(int, l.split())) for l in fo)
        for key, rows in groupby(lines, lambda row: (row[0], row[1], row[2] // 8)):
            g = list(rows)
            assert [v[2] % 8 for v in g] == list(range(8))
            print(*key, *map(sum, zip(*(v[3:] for v in g), strict=True)), file=out)
    py(
        old / "refine.py",
        data,
        w / "normalizers.json",
        w / "class-masks.txt.gz",
        w / "pair_classes.txt",
        base / "Schatten/exterior.gz",
        w / "refined.gz",
    )
    py(old / "condition.py", data, w, w / "refined.gz", w / "pooled.gz")
    normalize(w / "grouped.txt", w / "group-base.txt", w / "group-rounded.txt")
    run(
        w / "group_condition",
        w / "group-base.txt",
        w / "group-rounded.txt",
        w / "conditional-input.txt",
        w / "group-caps.bin",
    )
    intersect(w / "pooled.gz", w / "group-caps.bin", w / "exterior.gz")
    (w / "boolean-lift").touch()
    if args.geometry_only:
        return
    price(
        base,
        w,
        w / "fine-tails.txt",
        w / "query",
        here / "policy.json",
        w / "first-prices.json",
        False,
    )
    price(
        base,
        w,
        w / "fine-tails.txt",
        w / "query-dp",
        here / "dp-policy.json",
        w / "priced.json",
        False,
        w / "rank_dp",
        w / "first-prices.json",
    )
    verify(base, w)


if __name__ == "__main__":
    main()
