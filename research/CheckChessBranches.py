"""Rebuild the specified chess theorems under the configured Left to Solve toolchain."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", help="root module names, without .lean")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--out", type=Path, help="empty directory for compiler outputs")
    parser.add_argument("--formal", type=Path, help="configured formal-conjectures checkout")
    args = parser.parse_args()
    sources = Path(__file__).resolve().parent
    formal = (args.formal or sources.parent / ".oma/formal-conjectures").resolve()
    out = (args.out or Path(tempfile.mkdtemp(prefix="chess-certificate-"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        parser.error("--out must be empty")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    deps = {}

    def visit(name):
        if name in deps:
            return
        if not re.fullmatch(r"[A-Za-z0-9_]+", name):
            raise ValueError(f"Unexpected module name {name}")
        code = (sources / f"{name}.lean").read_text()
        imports = set(re.findall(r"^import\s+(\w+)\s*$", code, re.MULTILINE))
        deps[name] = {m for m in imports if (sources / f"{m}.lean").is_file()}
        for child in deps[name]:
            visit(child)

    for name in args.modules:
        visit(name)
    lp = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=formal, text=True)
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + lp.strip())

    def build(name):
        log = out / f"{name}.log"
        with log.open("w") as stream:
            cmd = ["lean", "-j1", f"--root={sources}", "-DautoImplicit=false",
                   "-DrelaxedAutoImplicit=false", "-DwarningAsError=true",
                   "-o", str(out / f"{name}.olean"), str(sources / f"{name}.lean")]
            result = subprocess.run(cmd, env=env, cwd=formal, stdout=stream, stderr=subprocess.STDOUT)
        output = log.read_text()
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output):
            if {n.strip() for n in group.split(",") if n.strip()} - allowed:
                raise RuntimeError(f"Unexpected axioms in {log}")
        if result.returncode:
            raise RuntimeError(f"Compiler failed for {name}. See {log}")
        return name

    pending = set(deps)
    done = set()
    running = {}
    print(f"Compiling {len(pending)} modules into {out}", flush=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        while pending or running:
            available = sorted(n for n in pending if deps[n] <= done)
            for name in available[:args.jobs - len(running)]:
                pending.remove(name)
                running[pool.submit(build, name)] = name
            if not running:
                raise RuntimeError("Cyclic dependency in the selected modules")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                name = future.result()
                running.pop(future)
                done.add(name)
                print(f"{len(done)}/{len(deps)} {name}", flush=True)


if __name__ == "__main__":
    main()
