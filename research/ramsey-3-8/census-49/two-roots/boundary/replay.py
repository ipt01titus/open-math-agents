"""Check the structural bound, the 16-vertex cover and the five local exclusions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PARENT = "bfb4bd05f56b1b8d17a172891ade11d51e472962b7a5c1b8a0d0820e7297c74a"
KERNEL = "e5aa2e783fe029bb1c6bae461bfcc9b31a892a54363dbde2a5fb73c375e4e6ae"
CATALOGUE = "Cover Catalogue All3 All2".split()
BOUND = "Rectangle ThirtySix Boundary Six Min Regular Layers Bands Matching EndCount Instantiate Patterns Examples".split()
MODULES = ["Sparse"] + CATALOGUE + BOUND + ["Sharp"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def generate(prior, kernel, d):
    for src, want in ((prior/"Parent.lean", PARENT), (kernel/"Codegree.lean", KERNEL)):
        if hashlib.sha256(src.read_bytes()).hexdigest() != want:
            raise ValueError("Unexpected input "+str(src))
    for source in ROOT.glob("*.lean"):
        shutil.copyfile(source, d/source.name)
    for name in ("gen.py", "root3.json", "root4.json"):
        shutil.copyfile(prior/"seedbuild"/name, d/name)
    for name in ("dispatch.py", "five.py", "counts.txt"):
        shutil.copyfile(ROOT/name, d/name)
    for script in ("dispatch.py", "five.py"):
        subprocess.run([sys.executable, "-B", script], cwd=d, check=True)
    for name in MODULES:
        if not (d/(name+".lean")).is_file():
            raise FileNotFoundError(name)

def audit(d):
    seen = set()
    reports = []
    for name in MODULES:
        log = (d/(name+".log")).read_text()
        if "sorry" in log or "error:" in log:
            raise ValueError("Check output for "+name)
        for thm,deps in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]",log):
            if set(x.strip() for x in deps.split(",")) - AXIOMS:
                raise ValueError((thm,deps))
            seen.add(thm)
            reports.append(thm+" ["+" ".join(deps.split())+"]")
    required = {"Sixteen."+t for t in ("split","all2","all3","pivot_below_49","common_three",
                "no_rectangle","regular_weight","layers","ring","matching","no_boundary","no_regular","dispatch","upper_tight",
                "remaining_two","remaining_three")}
    required.update("Audit.eliminate"+str(i) for i in range(5))
    if required-seen:
        raise ValueError("Missing axiom reports "+str(required-seen))
    return "\n".join(reports)+"\n"

def check(prior, kernel, d, jobs):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(d),str(kernel),str(prior),str(prior/"seedbuild"),
                                        env.get("LEAN_PATH","")])
    def run(names):
        for name in names:
            print("Checking",name,flush=True)
            log = d/(name+".log")
            with log.open("w") as out:
                proc = subprocess.run(["lean","-j2","-R",str(d),"-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false","-o",str(d/(name+".olean")),str(d/(name+".lean"))],
                    env=env, stdout=out, stderr=subprocess.STDOUT)
            if proc.returncode:
                raise RuntimeError(f"See {log}\n{log.read_text()[-1600:]}")
    run(["Sparse"])
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(run, (CATALOGUE, BOUND)))
    run(["Sharp"])
    result = audit(d)
    (d/"lean-check.txt").write_text(result)
    print(result)
    print("The remaining_two theorem is conditional on Middle and SmallCase.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior",type=Path,help="Build of ../degree-two/replay_lean.py")
    parser.add_argument("kernel",type=Path,help="Build of ../degree-two/kernel/replay.py")
    parser.add_argument("work",type=Path,help="New build directory")
    parser.add_argument("--jobs",type=int,choices=(1,2),default=1)
    parser.add_argument("--generate-only",action="store_true")
    args=parser.parse_args()
    prior, kernel, d = (p.resolve() for p in (args.prior, args.kernel, args.work))
    d.mkdir(parents=True, exist_ok=False)
    generate(prior,kernel,d)
    if not args.generate_only:
        check(prior,kernel,d,args.jobs)

if __name__=="__main__":
    main()
