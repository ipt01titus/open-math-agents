"""Rebuild the 47-edge argument from the three previous Lean builds."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MODULES = ("SixCandidates Adjacent Improved FourShared Bridge Rebuild Direct Exact "
           "Triple Overlap Switch Reroot OneGap Split Separated Profile TestPair "
           "PairHints Scan Label Avoid PairDegree LinkPair Frontier "
           "Deficit EqualDebt HighRoot TotalRoot SparseRoot FullRows PairRoute").split()
ALLOW = {"propext", "Classical.choice", "Quot.sound"}

def check(prior, kernel, boundary, d, launcher):
    for src, want in (
        (prior/"Parent.lean","bfb4bd05f56b1b8d17a172891ade11d51e472962b7a5c1b8a0d0820e7297c74a"),
        (kernel/"Codegree.lean","e5aa2e783fe029bb1c6bae461bfcc9b31a892a54363dbde2a5fb73c375e4e6ae"),
        (boundary/"Sharp.lean","f591281ca3aaefbec7824cd48af230654d8ada2c4fb40cc598674d9658b728f7"),
        (boundary/"small16.txt","5b74beceb3890a92f3332e975720de0ba60f4ae05dfd50e4f0e293015a823b2c")):
        if hashlib.sha256(src.read_bytes()).hexdigest() != want:
            raise ValueError("Unexpected input "+str(src))
    d.mkdir(parents=True, exist_ok=False)
    for src in ROOT.glob("*.lean"):
        shutil.copyfile(src,d/src.name)
    subprocess.run([sys.executable,"-B",str(ROOT/"scan.py"),str(boundary/"small16.txt"),str(d)],check=True)
    inputs = [boundary,kernel,prior,prior/"seedbuild"]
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
        if proc.returncode or "sorry" in result or "error:" in result:
            raise RuntimeError(f"See {log}\n{result[:1000]}")
        for thm,deps in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]",result):
            if set(x.strip() for x in deps.split(","))-ALLOW:
                raise ValueError((thm,deps))
            seen.add(thm)
            reports.append(thm+" ["+" ".join(deps.split())+"]")
    required = {"NextRoot."+t for t in ("candidates","adjacent","drop37","no_rectangle",
                "realize","reconstruct","tighten","density17","exact_extension","blocked",
                "switch_root","light","single_gap","equivalence","remaining_split",
                "no_sharing","boundary","no47","frontier_iff","remaining_frontier")}
    required.update("LastPair."+t for t in ("checked","label","avoid","pairDegree","impossiblePair"))
    required.update("RootCount."+t for t in ("bounds","exceptional","dense","select","assemble",
                "sparse_stop","lower97","full_rows","lift_three","lift_four","remaining","step",
                "masks","sound_test","combine_tests","by_pairs"))
    if required-seen:
        raise ValueError("Missing axiom reports "+str(required-seen))
    text="\n".join(reports)+"\n"
    (d/"lean-check.txt").write_text(text)
    print(text)
    print("RootCount.remaining and RootCount.step still need Three and Four.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior",type=Path,help="Build from ../../degree-two/replay_lean.py")
    parser.add_argument("kernel",type=Path,help="Build from ../../degree-two/kernel/replay.py")
    parser.add_argument("boundary",type=Path,help="Build from ../../boundary/replay.py")
    parser.add_argument("work",type=Path,help="New build directory")
    parser.add_argument("--launcher",nargs="+",default=["lean"],help="Optional wrapper ending in the Lean executable")
    args=parser.parse_args()
    check(*(p.resolve() for p in (args.prior,args.kernel,args.boundary,args.work)),args.launcher)

if __name__=="__main__":
    main()
