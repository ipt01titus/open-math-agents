"""Replay the Lean reductions in the pinned formal-conjectures Lake environment."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import witnesses

ROOT = Path(__file__).resolve().parent
PARENT = "bfb4bd05f56b1b8d17a172891ade11d51e472962b7a5c1b8a0d0820e7297c74a"
BOUND = "dae087376f53e96f7fffe786cf89ddbac3f5e11c2a870fed9293ea96e3c29a58"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def source(path, expected):
    content = path.read_bytes()
    if hashlib.sha256(content).hexdigest()!=expected:
        raise ValueError(f"Different source file {path}")
    return content.decode()

def prepare(parent, bound, d):
    (d/"Parent.lean").write_text(source(parent,PARENT))
    # Expose the private density theorem, without changing its proof.
    data = source(bound,BOUND).split("def Density : Prop :=",1)[0]
    data += """theorem forty : densityStatement := density_done
end Deldor14.RamseyDensity
end SeventeenVertices
#print axioms Deldor14.RamseyDensity.forty
"""
    (d/"Bound.lean").write_text(data)
    for name in ["Edge49","Regular","Projection","Groups","Conclusion"]:
        shutil.copyfile(ROOT/(name+".lean"),d/(name+".lean"))
    witnesses.generate(d)

def check_graphs(d):
    line = next(s for s in (d/"seedbuild/RCSevenData.lean").read_text().splitlines()
                if s.startswith("def seven : Array Code := "))
    data = json.loads(line.split(" := ")[1].replace("#",""))
    if data != [list(map(int,s.split())) for s in (ROOT/"seventeen.txt").read_text().splitlines()]:
        raise ValueError("The Lean graph labelling differs from the external search")

def audit(log, expected):
    found = set()
    for line in log.read_text().splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
        if match:
            name, deps = match.groups()
            if set(deps.split(", ")) - AXIOMS:
                raise ValueError(line)
            found.add(name)
            print(line)
    if not set(expected)<=found:
        raise ValueError(f"Missing audit in {log}")

def build(d,name,expected):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(d),str(d/"seedbuild"),env.get("LEAN_PATH","")])
    log = d/(name+".log")
    with log.open("w") as stream:
        result = subprocess.run(["lean","-j2","-R",str(d),"-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false","-o",str(d/(name+".olean")),str(d/(name+".lean"))],
            env=env,stdout=stream,stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"See {log}\n{log.read_text()[-2000:]}")
    audit(log,expected)

MODULES = {
    "Parent":[],
    "Bound":["Deldor14.RamseyDensity.forty"],
    "Edge49":["TwoContacts.no_two_at_49"],
    "Regular":["TwoContacts.common_at_most_four"],
    "Projection":["TwoContacts.degree_two_of_census"],
    "Hints":[],
    "Groups":["TwoContacts.certificate_of_coverage"],
    "Conclusion":["TwoContacts.degree_two","TwoContacts.conditional_value"],
}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parent",type=Path)
    parser.add_argument("bound",type=Path)
    parser.add_argument("work",type=Path,help="Fresh build directory")
    parser.add_argument("--jobs",type=int,default=4)
    args = parser.parse_args()
    d = args.work.resolve()
    d.mkdir(parents=True,exist_ok=False)
    prepare(args.parent,args.bound,d)
    subprocess.run([sys.executable,str(ROOT/"census/verify.py"),"--jobs",str(args.jobs),
        "--work-dir",str(d/"seedbuild")],check=True)
    check_graphs(d)
    for name,expected in MODULES.items():
        build(d,name,expected)
    print("Conditional proof checked. Remaining hypotheses: Coverage, H2 and H3.")

if __name__=="__main__":
    main()
