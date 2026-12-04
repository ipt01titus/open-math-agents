"""Generate Lean proofs for two pairs of positive Collatz starts.

With Lean 4.33.1 and the project's pinned Mathlib, run these commands from
the directory containing CollatzClockObstruction.lean:

    lake env lean -o CollatzClockObstruction.olean CollatzClockObstruction.lean
    lake env python3 make_collatz_replay.py --lean lean

Omit --lean to generate the sources without running the checker. A segment
contains at most eight checkpoint proofs to control peak memory. Every
checkpoint is an untrusted literal. Lean checks the initial power, all
intermediate jumps and the final value. The final modules print their axioms.
"""
import argparse
import os
import subprocess
from pathlib import Path

CASES = ((16382, 753531), (22964, 1049713))
SHORTCUTS_PER_JUMP = 224
JUMPS_PER_CHECK = 32
TABLE_BITS = 8


def short_step(value):
    return value // 2 if value % 2 == 0 else (3 * value + 1) // 2


def make_table():
    table = []
    for residue in range(1 << TABLE_BITS):
        value, multiplier = residue, 1
        for _ in range(TABLE_BITS):
            if value % 2:
                multiplier *= 3
            value = short_step(value)
        table.append((value, multiplier))
    return table


def checkpoints(index, steps, table):
    exponent = 6 * index + 5
    start = 3**exponent - 1
    values = [start]
    sizes = []
    remaining, tail = divmod(steps, SHORTCUTS_PER_JUMP)
    value = start
    while remaining:
        group = min(remaining, JUMPS_PER_CHECK)
        for _ in range(group * SHORTCUTS_PER_JUMP // TABLE_BITS):
            quotient, residue = divmod(value, 1 << TABLE_BITS)
            endpoint, multiplier = table[residue]
            value = endpoint + multiplier * quotient
        values.append(value)
        sizes.append(group)
        remaining -= group
    for _ in range(tail):
        value = short_step(value)
    if value != 1:
        raise ValueError(f"Incorrect trajectory for exponent {exponent}")
    return exponent, values, sizes, tail


def write_case(folder, index, steps, table):
    exponent, values, sizes, tail = checkpoints(index, steps, table)
    name = f"CollatzCase{index}"
    config = ["", "open CollatzClockObstruction", "open CollatzClockObstruction.Replay",
              "set_option maxRecDepth 200000", "set_option maxHeartbeats 24000000", ""]
    pieces = []
    regular = 8
    for first in range(0, len(sizes), regular):
        last = min(len(sizes), first + regular)
        module = f"{name}Part{len(pieces):02}"
        length = SHORTCUTS_PER_JUMP * sum(sizes[first:last])
        pieces.append((module, length))
        out = ["import CollatzClockObstruction", *config, f"namespace {module}", ""]
        for j in range(first, last + 1):
            out.append(f"private def p{j} : ℕ := {hex(values[j])}")
        for j in range(first, last):
            out.append(f"private theorem b{j} : walk {sizes[j]} p{j}=p{j+1} := by decide +kernel")
        out += [f"private theorem t{last} : orbit 0 (p{last}:ℤ)=(p{last}:ℤ) := rfl"]
        after = 0
        for j in reversed(range(first, last)):
            total = after + SHORTCUTS_PER_JUMP * sizes[j]
            out += [f"private theorem t{j} : orbit {total} (p{j}:ℤ)=(p{last}:ℤ) :=",
                    f"  join_walk {sizes[j]} {after} b{j} t{j+1}"]
            after = total
        out += [f"theorem segment : orbit {length} (p{first}:ℤ)=(p{last}:ℤ) := t{first}",
                f"end {module}", ""]
        (folder / f"{module}.lean").write_text("\n".join(out), encoding="utf-8")
    out = [*(f"import {m}" for m, _ in pieces), *config, f"namespace {name}", ""]
    out += [f"private def first : ℕ := {hex(values[0])}",
            f"private theorem start_eq : powThree {exponent}=first+1 := by decide +kernel",
            f"private theorem last_step : orbit {tail} (({hex(values[-1])}:ℕ):ℤ)=1 :=",
            f"  finish {tail} (by decide +kernel)"]
    proof, after = "last_step", tail
    for module, length in reversed(pieces):
        proof = f"join_parts {length} {after} {module}.segment (\n    {proof})"
        after += length
    out += [f"private theorem trace : orbit {steps} (first:ℤ)=1 :=",
            "  " + proof,
            f"theorem terminal : orbit {steps} ((3:ℤ)^{exponent}-1)=1 :=",
            f"  terminal_start {exponent} {steps} start_eq trace",
            f"private theorem lower_transfer : orbit {exponent+steps} (6*starter {index}+1)=1 :=",
            f"  upper_time {index} {steps} terminal",
            f"private theorem upper_transfer : orbit {exponent+6+steps} (6*starter {index+1}+1)=1 :=",
            f"  upper_time {index+1} {steps} (successor_time {index} {steps} (by decide) (by decide) terminal)",
            "private theorem mersenne (r t : ℕ) (h : orbit t (6*starter r+1)=1) :",
            "    orbit t ((2:ℤ)^(6*r+5)-1)=1 := by",
            "  have hpow := (starter_spec r).2.2",
            "  have he : (2:ℤ)^(6*r+5)-1=6*starter r+1 := by",
            "    rw [show 6*r+5=6*r+4+1 by omega, pow_succ, ← hpow]; ring",
            "  rwa [he]",
            f"theorem lower : orbit {exponent+steps} ((2:ℤ)^{exponent}-1)=1 :=",
            f"  mersenne {index} {exponent+steps} lower_transfer",
            f"theorem upper : orbit {exponent+6+steps} ((2:ℤ)^{exponent+6}-1)=1 :=",
            f"  mersenne {index+1} {exponent+6+steps} upper_transfer",
            f"end {name}", f"#print axioms {name}.lower", f"#print axioms {name}.upper", ""]
    (folder / f"{name}.lean").write_text("\n".join(out), encoding="utf-8")
    return [m for m, _ in pieces] + [name]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", nargs="?", type=Path, default=Path("."))
    parser.add_argument("--lean", help="Lean executable for checking generated modules in order")
    args = parser.parse_args()
    args.folder.mkdir(parents=True, exist_ok=True)
    table = make_table()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(args.folder.resolve()), env.get("LEAN_PATH", "")])
    for index, steps in CASES:
        modules = write_case(args.folder, index, steps, table)
        print(f"Generated {modules[-1]} in {len(modules)-1} segments.", flush=True)
        if args.lean:
            for m in modules:
                subprocess.run([args.lean, "-j1", "-o", f"{m}.olean", f"{m}.lean"],
                               cwd=args.folder, env=env, check=True)


if __name__ == "__main__":
    main()
