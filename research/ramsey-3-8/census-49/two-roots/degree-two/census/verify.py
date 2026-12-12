"""Rebuild the Ramsey census in a fresh directory inside a pinned Lake environment."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent
TARGET = "RCSeven"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def generate(directory):
    for source in SOURCE.iterdir():
        if source.is_file() and source.suffix in {".py", ".lean"}:
            shutil.copyfile(source, directory / source.name)

    commands = [
        ["gen.py", "4", "9"], ["gen.py", "5", "14"], ["emit.py"],
        ["rootgen.py", "3"], ["rootgen.py", "4"], ["glue.py"],
        ["emitroot.py"], ["genfinal.py"],
    ]
    for command in commands:
        subprocess.run([sys.executable, *command], cwd=directory, check=True)

def dependencies(directory):
    graph = {}
    def visit(name):
        if name in graph:
            return
        imports = []
        for line in (directory / (name + ".lean")).read_text().splitlines():
            if line.startswith("import "):
                other = line.split()[1]
                if (directory / (other + ".lean")).is_file():
                    imports.append(other)
        graph[name] = set(imports)
        for other in imports:
            visit(other)
    visit(TARGET)
    return graph

def build(directory, workers, lean):
    graph = dependencies(directory)
    total = len(graph)
    environment = os.environ.copy()
    environment["LEAN_PATH"] = str(directory) + os.pathsep + environment.get("LEAN_PATH", "")
    def compile_one(name):
        log = directory / (name + ".log")
        with log.open("w") as out:
            result = subprocess.run(
                [lean, "-R", str(directory), "-o", str(directory / (name + ".olean")),
                 str(directory / (name + ".lean"))],
                env=environment, stdout=out, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise RuntimeError(f"{name} failed\n{log.read_text()[-5000:]}")
    completed = set()
    futures = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while graph or futures:
            for name in list(graph):
                if len(futures) == workers:
                    break
                if graph[name] <= completed:
                    futures[pool.submit(compile_one, name)] = name
                    del graph[name]
            if not futures:
                raise RuntimeError(f"Unresolved imports: {sorted(graph)}")
            for future in wait(futures, return_when=FIRST_COMPLETED).done:
                future.result()
                completed.add(futures.pop(future))
            if len(completed) % 20 == 0:
                print(f"Lean modules {len(completed)}/{total}", flush=True)

    audit = (directory / (TARGET + ".log")).read_text()
    required = {line.split()[-1] for line in (directory / (TARGET + ".lean")).read_text().splitlines()
                if line.startswith("#print axioms ")}
    found = set()
    for line in audit.splitlines():
        match = re.fullmatch(r"'RamseyCensus\.(\w+)' depends on axioms: \[(.*)\]", line)
        if match:
            name, axioms = match.groups()
            if set(axioms.split(", ")) - ALLOWED_AXIOMS:
                raise RuntimeError(line)
            found.add(name)
    if found != required:
        raise RuntimeError(f"Missing axiom audit: {sorted(required - found)}\n{audit}")
    print(audit, end="")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--work-dir", type=Path, help="New directory for certificates, compiled modules and logs")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lean = shutil.which("lean")
    if not lean or "4.33.1" not in subprocess.check_output([lean, "--version"], text=True):
        parser.error("run this script using lake env in the pinned formal-conjectures checkout (Lean 4.33.1)")
    if args.work_dir:
        directory = args.work_dir.resolve()
        directory.mkdir(parents=True, exist_ok=False)
    else:
        directory = Path(tempfile.mkdtemp(prefix="ramsey-census-"))
    print(f"Work directory {directory}", flush=True)
    generate(directory)
    build(directory, args.jobs, lean)

if __name__ == "__main__":
    main()
