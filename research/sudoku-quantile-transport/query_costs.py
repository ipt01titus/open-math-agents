"""Price a finite, archived set of nonnegative two-band policies."""

from pathlib import Path
import subprocess
import json
import sys


def run(
    base, shadow, tails, work, policy, result, search, executable=None, baseline=None
):
    data = base / "Pruefdaten"
    prev = base / "research/sudoku-shadow-growth"
    last = base / "research/sudoku-chain-threshold"
    work.mkdir(parents=True, exist_ok=True)
    queries = json.loads(policy.read_text())
    (work / "queries.json").write_text(json.dumps(queries))
    with (work / "queries.txt").open("w") as out, (work / "selection").open(
        "w"
    ) as selection:
        for index, (r, i, w, p) in enumerate(queries):
            print(json.dumps([r, i, w, p], separators=(",", ":")), file=selection)
            a, b = dict(w), dict(p)
            print(
                index,
                r,
                i,
                *[a.get(j, 0) for j in range(28)],
                *[b.get(j, 0) for j in range(28)],
                file=out
            )

    def py(path, *args):
        subprocess.run([sys.executable, "-B", path, *args], check=True)

    subprocess.run(
        [
            executable or shadow / "shadow",
            data / "both.txt",
            data / "blockers.txt",
            data / "preceding/bands/preceding/base/fills.txt",
            work / "queries.txt",
            work / "curves.txt",
        ],
        check=True,
    )
    py(
        prev / "classes.py",
        data,
        shadow / "triples.txt",
        work / "queries.json",
        work / "classes.json",
    )
    py(prev / "integrate.py", data, work, work / "costs.json")
    bank = policy.with_suffix(".prices")
    py(
        last / "price_selected.py",
        data,
        work,
        tails,
        work / "costs.json",
        work / "selection",
        bank,
        work / "new.json",
        *(["--search"] if search else [])
    )
    py(
        last / "merge_tables.py",
        baseline or base / "Schwellenwerte/priced.json",
        work / "new.json",
        result,
    )


if __name__ == "__main__":
    run(
        *map(Path, sys.argv[1:7]),
        "--search" in sys.argv,
        *(map(Path, sys.argv[7:9]) if len(sys.argv) > 8 else [])
    )
