"""Replay the clean-root argument after the four preceding Lean builds."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ("Private28 LocalBlock Charged CleanWing Lost WalkBound TenEdges Shared Separate FillPair "
           "FourPivot CapPivot Budget PivotExists NoRegular Cut36 "
           "Distance RowDistance Windows28 Witness28 Table28 Result28").split()
ALLOW = {"propext", "Classical.choice", "Quot.sound"}

def check(prior, kernel, boundary, parent, d, launcher):
    for src, want in (
        (parent/"PairRoute.lean","b2f6b70b678942801c1c4b4f1c66a0b2a98fe20c143258a7ffcae1f685844461"),
        (parent/"FullRows.lean","f7a9d893b9aa2903bf4d6d9b066ab79681cd1367b576a98c06c6cc6ae2af818f"),
        (parent/"SparseRoot.lean","8fe09cc675ccc0bf89308a10b35cfc94586f99711f4687cecb2ff0645f3dd67e")):
        if hashlib.sha256(src.read_bytes()).hexdigest() != want:
            raise ValueError("Unexpected input "+str(src))
    d.mkdir(parents=True, exist_ok=False)
    for src in ROOT.glob("*.lean"):
        shutil.copyfile(src,d/src.name)
    inputs = [parent,boundary,kernel,prior,prior/"seedbuild"]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(d)]+list(map(str,inputs))+[env.get("LEAN_PATH","")])
    seen=set()
    reports=[]
    for name in MODULES:
        if any((old/(name+".olean")).exists() for old in inputs):
            raise RuntimeError("Module name collision: "+name)
        src = d/(name+".lean")
        print("Checking",name,flush=True)
        log = d/(name+".log")
        with log.open("w") as out:
            proc = subprocess.run(launcher+["-j2","-R",str(d),"-DautoImplicit=false",
                "-DrelaxedAutoImplicit=false","-o",str(d/(name+".olean")),str(src)],
                env=env,stdout=out,stderr=subprocess.STDOUT)
        result=log.read_text()
        if proc.returncode or "sorry" in result or "error:" in result or "warning:" in result:
            raise RuntimeError(f"See {log}\n{result[:1000]}")
        for thm,deps in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]",result):
            if set(x.strip() for x in deps.split(","))-ALLOW:
                raise ValueError((thm,deps))
            seen.add(thm)
            reports.append(thm+" ["+" ".join(deps.split())+"]")
    required = {"Sixteen.four_clean","Sixteen.reject31"}
    required.update("CleanRoot."+t for t in
        ("bound total blockedHere near_of_budget noFull forbid limit30 matching shared_stop "
         "separated fill lights pivots no98 no97 restore remaining step separate_neighbors spacing "
         "at_least_four below_of_window four_of_window by_windows lift_entry window_of_cover "
         "audit by_cover step_by_cover").split())
    if required-seen:
        raise ValueError("Missing axiom reports "+str(required-seen))
    text="\n".join(reports)+"\n"
    (d/"lean-check.txt").write_text(text)
    print(text)
    print("CleanRoot.by_cover still needs Cover table 3 35 and Cover table 4 30.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior",type=Path,help="Build from ../../../degree-two/replay_lean.py")
    parser.add_argument("kernel",type=Path,help="Build from ../../../degree-two/kernel/replay.py")
    parser.add_argument("boundary",type=Path,help="Build from ../../../boundary/replay.py")
    parser.add_argument("parent",type=Path,help="Build from ../replay.py")
    parser.add_argument("work",type=Path,help="New build directory")
    parser.add_argument("--launcher",nargs="+",default=["lean"],help="Optional wrapper ending in the Lean executable")
    args=parser.parse_args()
    check(*(p.resolve() for p in (args.prior,args.kernel,args.boundary,args.parent,args.work)),args.launcher)

if __name__=="__main__":
    main()
