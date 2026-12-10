"""Rebuild either the small census or the rooted order-17 census using the pinned Lean kernel."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

source = Path(__file__).resolve().parent
directory = Path(tempfile.mkdtemp(prefix="ramsey-census-"))
print(f"Certificate directory {directory}", flush=True)
version = subprocess.check_output(["lean", "--version"], text=True)
if "4.33.1" not in version:
    raise RuntimeError("Run using lake env in the pinned formal-conjectures checkout")
if sys.argv[1:] not in ([], ["--rooted"]):
    raise SystemExit("usage: verify.py [--rooted]")
rooted = bool(sys.argv[1:])
for name in ["RCBase", "RCChecker", "RCAxis", "RCValid", "RCExamples"] + (["RCRoot", "RCEmbed", "RCSeed", "RCThree", "RCSeven", "RC22"] if rooted else []):
    shutil.copyfile(source / (name + ".lean"), directory / (name + ".lean"))
subprocess.run(["node", str(source / "census.mjs"), "--rooted-lean-dir" if rooted else "--lean-dir", str(directory)], check=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(directory) + os.pathsep + env.get("LEAN_PATH", "")
dependencies = {}
def visit(name):
    if name in dependencies:
        return
    deps = {m for m in re.findall(r"^import (\w+)$", (directory / (name+".lean")).read_text(), re.M)
            if (directory / (m+".lean")).is_file()}
    dependencies[name] = deps
    for m in deps:
        visit(m)
targets = ["RCL4_9", "RCL5_13", "RCL5_14", "RCExamples"]
if rooted:
    targets += ["RCThree", "RCSeven", "RCTerminal", "RC22"]
for target in targets:
    visit(target)
def compile_one(name):
    with (directory / (name+".log")).open("w") as log:
        proc = subprocess.run(["lean", "-R", str(directory), "-o", str(directory / (name+".olean")),
                               str(directory / (name+".lean"))], env=env, stdout=log, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(name + "\n" + (directory / (name+".log")).read_text()[-5000:])
done, running = set(), {}
with ThreadPoolExecutor(max_workers=4) as pool:
    while dependencies or running:
        for name in list(dependencies):
            if len(running) >= 4:
                break
            if dependencies[name] <= done:
                running[pool.submit(compile_one, name)] = name
                del dependencies[name]
        if not running:
            raise RuntimeError("Unresolved module dependencies")
        for future in wait(running, return_when=FIRST_COMPLETED).done:
            future.result()
            done.add(running.pop(future))
for target in targets:
    audit = (directory / (target+".log")).read_text()
    expected = re.findall(r"^#print axioms (\w+)", (directory / (target+".lean")).read_text(), re.M)
    for declaration in expected:
        match = re.search(r"'RamseyCensus\." + declaration + r"' depends on axioms: \[(.*?)\]", audit)
        if not match or set(match.group(1).split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError("Missing or unexpected axiom audit: " + declaration)
    print(audit, end="")
