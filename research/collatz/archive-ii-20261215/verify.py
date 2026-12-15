"""Run all numerical checks in this archive with Python 3.12 and NumPy."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def run_check(path):
    if path.suffix == ".py":
        command = [sys.executable, "-B", path.name]
    else:
        blocks = re.findall(r"```python\n(.*?)\n```", path.read_text(encoding="utf-8"), re.S)
        if not blocks:
            return path.name, None
        command = [sys.executable, "-B", "-c", "\n\n".join(blocks)]
    result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    return path.name, result


def main():
    if not __debug__ or __import__('os').environ.get('PYTHONOPTIMIZE'):
        raise SystemExit('Enable assertions and unset PYTHONOPTIMIZE.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    files = sorted(ROOT.glob("collatz_*.py")) + sorted(ROOT.glob("collatz_*.md"))
    if len(files) != 40:
        raise SystemExit("Expected 40 source files in the archive directory.")
    failed = passed = 0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for name, result in pool.map(run_check, files):
            if result is None:
                print("TEXT", name, flush=True)
                continue
            if result.returncode:
                failed += 1
                print("FAIL", name, result.stderr, flush=True)
            else:
                passed += 1
                print("PASS", name, result.stdout.strip(), flush=True)
    print(f"{passed} passed, {failed} failed, {len(files)-passed-failed} text only")
    if failed or passed != 36:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
