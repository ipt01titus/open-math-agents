"""Rebuild the Collatz switching certificates with Python 3 and Lean 4.33.1."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


NAMESPACE = "CollatzGuardedSwitch"
HEADER = f"namespace {NAMESPACE}\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n"
FOOTER = f"\nend {NAMESPACE}\n"


def make_certificate(work):
    """Split the interval [3,24571) into dyadic blocks to bound kernel memory."""
    modules, joins, interval_proof = [], [], []

    def joined(start, depth):
        left = f"c_{start}_{depth - 1}"
        right = f"c_{start + 2 ** (depth - 1)}_{depth - 1}"
        return (f"theorem c_{start}_{depth} : checkBlock 44282 172 {depth} {start} = true :=\n"
                f"  Bool.and_eq_true_iff.mpr ⟨{left}, {right}⟩")

    def local_tree(start, depth, lines):
        if depth <= 7:
            lines.append(f"theorem c_{start}_{depth} : checkBlock 44282 172 "
                         f"{depth} {start} = true := by decide +kernel")
        else:
            local_tree(start, depth - 1, lines)
            local_tree(start + 2 ** (depth - 1), depth - 1, lines)
            lines.append(joined(start, depth))

    def make_blocks(start, depth):
        if depth > 9:
            make_blocks(start, depth - 1)
            make_blocks(start + 2 ** (depth - 1), depth - 1)
            joins.append(joined(start, depth))
        else:
            name = f"SwitchBlock{start}"
            modules.append(name)
            lines = []
            local_tree(start, depth, lines)
            (work / f"{name}.lean").write_text(
                "import CollatzSwitchCore\n" + HEADER + "\n".join(lines) + FOOTER,
                encoding="utf-8")

    start = 3
    while start < 24571:
        depth = (24571 - start).bit_length() - 1
        stop = start + 2 ** depth
        make_blocks(start, depth)
        interval_proof.extend([
            f"  by_cases b{start} : n < {stop}",
            f"  · exact checked 44282 172 {depth} {start} n c_{start}_{depth} (by omega) (by omega)"
        ])
        start = stop
    interval_proof.append("  omega")
    imports = "".join(f"import {name}\n" for name in modules)
    statement = ("theorem base_checked (n : Nat) (lo : 3 ≤ n) (hi : n < 24571) : "
                 "escapes 44282 (n:Int) 172 (n:Int) = true := by")
    (work / "CollatzSwitchCertificate.lean").write_text(
        imports + HEADER + "\n".join(joins + [statement] + interval_proof) + FOOTER,
        encoding="utf-8")
    return modules + ["CollatzSwitchCertificate"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean executable (default: lean on PATH)")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        parser.error(f"Lean executable not found: {args.lean}")
    lean = str(Path(lean).absolute())
    sources = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="collatz-switch-") as directory:
        work = Path(directory)
        originals = ["CollatzSwitchCore", "CollatzGuardedSwitch", "CollatzTwoOddSwitch",
                     "CollatzSwitchExamples", "CollatzSwitchReduction"]
        for name in originals:
            shutil.copyfile(sources / f"{name}.lean", work / f"{name}.lean")
        modules = originals[:1] + make_certificate(work) + originals[1:]
        environment = dict(os.environ, LEAN_PATH=str(work))
        for name in modules:
            print(f"Checking {name}", flush=True)
            result = subprocess.run(
                [lean, "-j1", "-o", f"{name}.olean", f"{name}.lean"], cwd=work, env=environment,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            if "sorryAx" in result.stdout or "declaration uses 'sorry'" in result.stdout:
                raise RuntimeError(f"Incomplete proof in {name}")
    print("All switching certificates checked.")


if __name__ == "__main__":
    main()
