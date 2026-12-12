#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Rebuild the enumeration and run both exclusion tests in a fresh directory."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DIGEST = "54fc6849e6dd8676bad9892669d2af9f6c430968ba2b5fef7a4c3fdf8dd7d83f"


def canonical(graph):
    """Split vertices by neighbor counts to each cell; individualize a tied cell."""
    def refine(cells):
        while True:
            new=[]
            for cell in cells:
                parts={}
                for v in cell:
                    sig=tuple(sum((graph[v]>>x)&1 for x in part) for part in cells)
                    parts.setdefault(sig,[]).append(v)
                new.extend(parts[key] for key in sorted(parts))
            if len(new)==len(cells):
                return new
            cells=new

    def visit(cells):
        cells=refine(cells)
        tie=min(((len(c),i) for i,c in enumerate(cells) if len(c)>1),default=None)
        if tie is None:
            order=[c[0] for c in cells]
            return tuple(sum(((graph[v]>>x)&1)<<i for i,x in enumerate(order)) for v in order)
        _,i=tie
        cell=cells[i]
        return min(visit(cells[:i]+[[v],[x for x in cell if x!=v]]+cells[i+1:]) for v in cell)
    return visit([list(range(len(graph)))])


def independent_sets(rows):
    sets=[0]
    for v,row in enumerate(rows):
        sets += [s | (1<<v) for s in sets if not (row & s)]
    return sets


def r35():
    catalogue={0:{()}}
    for n in range(1,15):
        result=set()
        for graph in catalogue[n-1]:
            sets=independent_sets(graph)
            fours=[s for s in sets if bin(s).count('1')==4]
            for a in sets:
                if all(a&s for s in fours):
                    g=tuple(row|((a>>i)&1)<<(n-1) for i,row in enumerate(graph))+(a,)
                    result.add(canonical(g))
        catalogue[n]=result
    print('All (3,5) graphs at orders 0..14:',[len(v) for v in catalogue.values()],flush=True)
    return catalogue


def compare(cwd, name, args):
    output = subprocess.check_output([str(cwd / name)] + args, cwd=cwd)
    print(output.decode(), end="", flush=True)
    if output.splitlines() != (ROOT / (name + ".log")).read_bytes().splitlines():
        raise ValueError("Unexpected results from " + name)


def replay(cwd, jobs):
    small = r35()
    if [len(small[i]) for i in range(15)] != [1,1,2,3,7,13,32,71,179,290,313,105,12,1,0]:
        raise ValueError("Unexpected small graph counts")
    for n, graphs in small.items():
        with (cwd / ("small%d.txt" % n)).open("w") as f:
            for graph in sorted(graphs):
                print(*graph, file=f)
    for name in ("generate", "audit", "extensions"):
        subprocess.run([os.environ.get("CXX","c++"), "-std=c++17", "-O3", "-pthread",
                        str(ROOT / (name + ".cpp")), "-o", str(cwd / name)], check=True)
    compare(cwd, "generate", ["49", jobs])
    h = hashlib.sha256()
    with (cwd / "cores.bin").open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    print("Catalogue SHA-256", h.hexdigest(), flush=True)
    if h.hexdigest() != DIGEST:
        raise ValueError("Unexpected catalogue digest")
    compare(cwd, "audit", [])
    compare(cwd, "extensions", ["44", "49", jobs, "0"])
    print("Reproduced all counts, digest, audit and exclusion results.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=8, help="worker threads, 1 to 64")
    args = p.parse_args()
    if not 1 <= args.jobs <= 64 or sys.byteorder != "little":
        p.error("Use a little-endian host and 1 to 64 threads")
    with tempfile.TemporaryDirectory() as tmp:
        replay(Path(tmp), str(args.jobs))
