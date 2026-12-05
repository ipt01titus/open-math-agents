"""Reproduce the exterior-erasure bounds; requires Python 3.10+ and a C++20 compiler."""

import argparse, base64, gzip, importlib.util, json, os, shutil, subprocess, sys
from collections import defaultdict
from contextlib import nullcontext
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "sudoku-private-clues"
sys.path.insert(0, str(OLD))
spec = importlib.util.spec_from_file_location("private_verify", OLD / "verify.py")
previous = importlib.util.module_from_spec(spec)
spec.loader.exec_module(previous)
from regions import build
from kernels import norms
from box_kernel import make_all
from outer import aggregate, Exterior
from edges import Edges
from digits import make as make_digits, tighten

INTERVALS = previous.INTERVALS
DIGITS = [
    ("broad", 2),
    ("profile4", 4),
    ("profile5", 2),
    ("sparse", 4),
    ("profile3", 4),
    ("dense", 4),
]
BOX = ["core", "upper", "wide"]


def old_files(source, dest):
    dest.mkdir(exist_ok=True, parents=True)
    for p in source.iterdir():
        q = dest / p.name
        if p.is_file() and not q.exists():
            q.symlink_to(p.resolve())


def make_rank_scores(work):
    scores = work / "incoming-scores.txt"
    with (work / "profiles.txt").open() as src, (work / "box.txt").open() as boxes, scores.open(
        "w"
    ) as dest:
        for first, second in zip(src, boxes, strict=True):
            name, *raw = first.split()
            name2, *pop = second.split()
            assert name == name2 and len(raw) == 55000 and len(pop) == 1000
            result = [[0] * 55 for _ in range(28)]
            for q, v in enumerate(pop):
                row = list(map(int, raw[55 * q : 55 * (q + 1)]))
                assert sum(row) == int(v)
                destrow = result[q // 100 + q // 10 % 10 + q % 10]
                for h, n in enumerate(row):
                    destrow[h] += n
            print(name, *(n for v in result for n in v), file=dest)
    stage = work / "incoming-transfer"
    stage.mkdir(exist_ok=True)
    for name in ("bands.txt", "good.txt", "fills.txt", "local27.txt", "weights.txt", "triples.txt"):
        if not (stage / name).exists():
            (stage / name).symlink_to((work / name).resolve())
    if not (stage / "score.txt").exists():
        (stage / "score.txt").symlink_to(scores.resolve())
    previous.make_scores(stage, work / "incoming-counts.txt")


def regenerate(work, base, jobs):
    if base is None:
        base = work / "previous"
        base.mkdir(exist_ok=True)
        previous.regenerate(base, jobs)
        previous.replay(base)
    old_files(base, work)
    (work / "ordered").mkdir(exist_ok=True)
    path = work / "ordered/plain.joint"
    if not path.exists():
        path.symlink_to((base / "ordered/plain.joint").resolve())
    env = {**os.environ, "OMP_NUM_THREADS": str(jobs)}

    def run(*cmd):
        subprocess.run(cmd, cwd=work, check=True, env=env)

    names = [
        "incoming",
        "box_scores",
        "score",
        "boundary",
        "full_pencil",
        "direct",
        "return_edges",
        "digit_shapes",
    ]
    for name in names:
        run(
            os.environ.get("CXX", "g++"),
            "-O3",
            "-march=native",
            "-std=c++20",
            "-fopenmp",
            ROOT / (name + ".cpp"),
            "-o",
            "ext-" + name,
        )
    run(
        os.environ.get("CXX", "g++"),
        "-O3",
        "-march=native",
        "-std=c++20",
        OLD / "fusion.cpp",
        "-o",
        "ext-fusion",
    )
    run("./ext-digit_shapes", "digit-shapes.txt")
    make_digits(work / "digit-shapes.txt", work / "digit-caps.txt", [7, 0, 1, 4])
    run("./ext-incoming", "bands.txt", "incoming.mom")
    run("./ext-box_scores", "bands.txt", "box-scores.mom")
    run("./ext-score", "bands.txt", "profiles.txt")
    make_rank_scores(work)
    run("./ext-return_edges", "bands.txt", "returns.txt")
    run("./ext-boundary", "bands.txt", "all-boundary.txt")
    aggregate(work, work / "all-boundary.txt", work / "exterior.txt")
    if (work / "exterior.txt").read_bytes() != (ROOT / "exterior-counts.txt").read_bytes():
        raise ValueError("published exterior totals differ")
    subset = []
    for i, line in enumerate((work / "all-boundary.txt").open()):
        if i // 28 in (0, 57, 415) and i % 28 in (6, 9, 10, 12):
            subset.append(line)
    (work / "boundary-check.txt").write_text("".join(subset))
    run(
        "./ext-direct",
        "bands.txt",
        "incoming.mom",
        "incoming-scores.txt",
        "box-scores.mom",
        "boundary-check.txt",
    )
    run("./ext-full_pencil", "full-pencil.txt")
    if (work / "full-pencil.txt").read_bytes() != (ROOT / "expected-pencil.txt").read_bytes():
        raise ValueError("full pencil")
    matrix = base / "ordered/pair-dense.matrices"
    policies = []
    for pol, scale in DIGITS:
        dest = work / (pol + ".norm")
        norms(work / "incoming.mom", work / "pairmom.txt", dest, pol, scale)
        policies.append((pol, scale, dest))
    extra = [(p, 4, work / (p + ".norm")) for p in BOX]
    make_all(work / "box-scores.mom", work / "pairmom.txt", extra)
    for name, scale, dest in policies + extra:
        nxt = work / (name + ".matrices")
        run(
            "./ext-fusion",
            "bands.txt",
            "box.txt",
            "triples.txt",
            dest,
            "norms.txt",
            name + ".joint",
            str(scale),
            matrix,
            nxt,
        )
        if matrix.parent == work:
            matrix.unlink()
        matrix = nxt
    shutil.copyfile(work / (BOX[-1] + ".joint"), work / "ordered/pair-dense.joint")


def unpack(path):
    return json.loads(gzip.decompress(base64.b85decode(b"".join(path.read_bytes().split()))))


def cost(system, entries):
    value = Fraction()
    covered = defaultdict(Fraction)
    seen = set()
    for raw, num in entries:
        r = previous.tuple_key(raw)
        assert r not in seen and type(num) is int and num > 0
        seen.add(r)
        weight = Fraction(num, 10**13)
        terms, b = system.rows[r]
        value += weight * b
        for v, c in terms.items():
            covered[v] += weight * c
    for v, cap in system.caps.items():
        assert cap >= 0
        value += cap * max(0, system.objective.get(v, 0) - covered[v])
    return value.numerator // value.denominator


def system_for(work, interval, keys, edges=None, exterior=None):
    system, _ = build(work, interval, keys)
    for key in keys:
        if key[0] == "edges":
            if edges is None:
                edges = Edges(work)
            system.rows[key] = edges.row(key, system)
        if key[0] == "exterior":
            if exterior is None:
                exterior = Exterior(work)
            system.rows[key] = exterior.row(key, system)
    tighten(work, system)
    return system


def replay(work):
    out = []
    edges = Edges(work)
    certificates = unpack(ROOT / "dual.b85")
    for interval, entries in zip(INTERVALS, certificates, strict=True):
        keys = {previous.tuple_key(r) for r, n in entries}
        obj = system_for(work, interval, keys, edges)
        value = cost(obj, entries)
        out.append("certified %d %d %d\n" % (*interval, value))
    result = "".join(out)
    print(result, end="", flush=True)
    assert result == (ROOT / "expected.txt").read_text()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path)
    p.add_argument(
        "--previous", type=Path, help="directory containing the regenerated preceding certificate"
    )
    p.add_argument("--jobs", type=int, choices=range(1, 9), default=2)
    p.add_argument("--replay", action="store_true")
    a = p.parse_args()
    if a.replay and not a.work:
        p.error("--replay requires --work")
    with nullcontext(a.work) if a.work else TemporaryDirectory() as folder:
        work = Path(folder).resolve()
        work.mkdir(exist_ok=True, parents=True)
        if not a.replay:
            regenerate(work, a.previous.resolve() if a.previous else None, a.jobs)
        replay(work)
