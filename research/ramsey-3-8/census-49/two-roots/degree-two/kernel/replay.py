"""Replay the unconditional degree-two proof in the pinned Lake environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PARENT = "bfb4bd05f56b1b8d17a172891ade11d51e472962b7a5c1b8a0d0820e7297c74a"
MODULES = ["Mask", "Engine", "Obstruction", "Tree", "Pool", "Walk", "Selection",
           "Permute", "WalkProof", "Tables", "Pools0", "Pools1", "Pools2", "First"]
MODULES += [f"Split{i}" for i in range(7)] + ["Controls","Final","Codegree"]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def generate(prior, d):
    if hashlib.sha256((prior/"Parent.lean").read_bytes()).hexdigest() != PARENT:
        raise ValueError("Parent source differs from the checked reduction")
    data = (prior/"seedbuild/RCSevenData.lean").read_text()
    row = next(s for s in data.splitlines() if s.startswith("def seven : Array Code := "))
    graphs = json.loads(row.split(" := ")[1].replace("#", ""))
    if len(graphs) != 7 or any(len(g) != 17 for g in graphs):
        raise ValueError("Expected seven graphs of order 17")
    (d/"seventeen.txt").write_text("".join(" ".join(map(str,g))+"\n" for g in graphs))
    for src in ROOT.glob("*.lean"):
        shutil.copyfile(src, d/src.name)
    for prog in ("enumerate", "make"):
        subprocess.run([os.environ.get("CXX","c++"), "-std=c++17", "-O3",
                        str(ROOT/(prog+".cpp")), "-o", str(d/prog)], check=True)
    subprocess.run([str(d/"enumerate")], cwd=d, check=True)
    with (d/"proofs.txt").open("w") as out:
        subprocess.run([str(d/"make")], stdout=out, cwd=d, check=True)
    for script in ("tables", "pools", "split"):
        subprocess.run([sys.executable, "-B", str(ROOT/(script+".py"))], cwd=d, check=True)
    for name in MODULES:
        if not (d/(name+".lean")).is_file():
            raise FileNotFoundError(name)

def audit(log):
    names = set()
    for name, deps in re.findall(r"'([^'\n]+)' depends on axioms: \[([^\]]*)\]",log):
        if set(x.strip() for x in deps.split(",")) - AXIOMS:
            raise ValueError((name,deps))
        names.add(name)
    return names

def check(prior, d):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(d),str(prior),str(prior/"seedbuild"),
                                        env.get("LEAN_PATH","")])
    for name in MODULES:
        print("Checking", name, flush=True)
        log = d/(name+".log")
        with log.open("w") as out:
            result = subprocess.run(["lean","-j1","-R",str(d),"-DautoImplicit=false",
                        "-DrelaxedAutoImplicit=false","-o",str(d/(name+".olean")),
                        str(d/(name+".lean"))],env=env,stdout=out,stderr=subprocess.STDOUT)
        output = log.read_text()
        if result.returncode or "declaration uses 'sorry'" in output:
            raise RuntimeError(f"See {log}\n{output[-1600:]}")
        names = audit(output)
        if name == "Codegree":
            for t in ("row_degree","three_private","codegree_bound","four_forces_seven"):
                if "TwoContacts.Kernel."+t not in names:
                    raise ValueError("Missing axiom report for "+t)
            print(output.strip())
        if name == "Controls":
            for t in ("positive","falseConflict","earlyStop"):
                if "TwoContacts.Kernel.Controls."+t not in names:
                    raise ValueError("Missing axiom report for "+t)
            print(output.strip())
        if name == "Final":
            for t in ("coverage","degree_two_closed","remaining"):
                if "TwoContacts.Kernel."+t not in names:
                    raise ValueError("Missing axiom report for "+t)
            print(output.strip())
    print("H1 proved. The value 28 still depends on H2 and H3.")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prior", type=Path, help="Build from ../replay_lean.py")
    parser.add_argument("work", type=Path, help="New directory for these certificates")
    parser.add_argument("--generate-only", action="store_true", help="Skip Lean")
    args = parser.parse_args()
    prior, d = args.prior.resolve(), args.work.resolve()
    d.mkdir(parents=True,exist_ok=False)
    generate(prior,d)
    if not args.generate_only:
        check(prior,d)

if __name__ == "__main__":
    main()
