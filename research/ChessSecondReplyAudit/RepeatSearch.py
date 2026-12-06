"""Repeat the finite-horizon searches using both engines from the preceding research archive."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    here = Path(__file__).resolve().parent
    archive = here.parent / "ChessOpeningValues" / "Schach-Eroeffnungswerte-und-neun-Zuege.zip"
    with tempfile.TemporaryDirectory() as work:
        temp = Path(work)
        with ZipFile(archive) as base:
            base.extractall(temp)
        subprocess.run(["node", str(here / "Audit.mjs"), str(temp)], check=True)
        subprocess.run([sys.executable, str(temp / "BuildProbes.py")], check=True)

        fens = (temp / "positions.fen").read_text().splitlines()
        values = (temp / "expected.txt").read_text().splitlines()
        if len(fens) != 14610 or len(values) != len(fens):
            raise ValueError("Unexpected enumeration size")
        expected = [int(row.split()[1]) for row in values]
        binary_dir = temp / "replay" / "frontier-four"
        step = 32

        def check(task):
            implementation, start = task
            section = fens[start:start + step]
            run = subprocess.run(
                [str(binary_dir / implementation), "W", "5"],
                input="\n".join(section) + "\n", capture_output=True, text=True, check=True,
            )
            output = run.stderr if implementation == "Probe" else run.stdout
            results = [tuple(map(int, row.split())) for row in output.splitlines()]
            target = list(enumerate(expected[start:start + len(section)]))
            if results != target:
                raise ValueError(f"{implementation}, first row {start}: {results!r} != {target!r}")
            return len(section)

        tasks = ((implementation, start) for start in range(0, len(fens), step)
                 for implementation in ("Probe", "ProbeIndependent"))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            checked = sum(pool.map(check, tasks))
        print(f"Matched {checked} distances over {len(fens)} positions and two engines.")


if __name__ == "__main__":
    main()
