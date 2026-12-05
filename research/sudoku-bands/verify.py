"""Recompute the Sudoku band certificate. Run from a checkout of this branch."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LIMIT = 8


def verify(work):
    def run(args, source=None, dest=None):
        with (work / source if source else Path(os.devnull)).open("rb") as stdin:
            if dest:
                with (work / dest).open("wb") as stdout:
                    subprocess.run(args, cwd=work, stdin=stdin, stdout=stdout, check=True)
            else:
                subprocess.run(args, cwd=work, stdin=stdin, check=True)

    def verify_output(name):
        actual = (work / name).read_text().splitlines()
        expected = (ROOT / "expected.txt").read_text().splitlines()
        for line in actual:
            print(line, flush=True)
        return actual == [line for line in expected if line.split()[0] in
                          ({"cross"} if name == "upper.txt" else {"grids", "per_grid", "lower"})]

    for name in ("band_types", "local", "strong_counts", "profiles", "rect", "triples",
                 "redundancy", "weight", "crosscheck"):
        run([os.environ.get("CXX", "g++"), "-O3", "-std=c++20", str(ROOT / (name+".cpp")), "-o",name])
    run(["./band_types"], dest="bands.txt")
    run(["./local"], "bands.txt", "local.txt")
    run(["./profiles", "eligible.bin"], "bands.txt")
    run(["./triples", "fills.txt", "triples.txt"])
    run(["./strong_counts", "profile"], dest="strong.txt")
    run(["./rect", "boxes.bin"])
    run([sys.executable, ROOT / "bounds.py", ".", "lower"])
    run(["./weight"], "lower_input.txt", "lower.txt")
    if not verify_output("lower.txt"):
        raise ValueError("unexpected lower bound")
    run(["./redundancy", str(LIMIT)], "bands.txt", "redundancy.txt")
    run(["./crosscheck", str(LIMIT), "redundancy.txt"])
    run([sys.executable, ROOT / "bounds.py", ".", str(LIMIT)], dest="upper.txt")
    if not verify_output("upper.txt"):
        raise ValueError("unexpected upper bounds")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        verify(Path(temp))
