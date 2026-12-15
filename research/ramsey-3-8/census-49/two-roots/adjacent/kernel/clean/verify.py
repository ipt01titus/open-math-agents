"""Reproduce the external search or check an existing census file."""
import argparse
import hashlib
from pathlib import Path
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DIGEST = "54fc6849e6dd8676bad9892669d2af9f6c430968ba2b5fef7a4c3fdf8dd7d83f"

def build_census(tmp, jobs):
    # Reuse the root census generator with the same deterministic input.
    sys.path.insert(0,str(ROOT.parents[3]))
    from replay import r35, compare
    for n, graphs in r35().items():
        with (tmp/("small%d.txt"%n)).open("w") as out:
            for graph in sorted(graphs):
                print(*graph,file=out)
    compile_cpp(ROOT.parents[3]/"generate.cpp",tmp/"generate")
    compare(tmp,"generate",["49",str(jobs)])
    return tmp/"cores.bin"

def compile_cpp(src, exe):
    subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3","-pthread",
                    str(src),"-o",str(exe)],check=True)

def same(path,reference):
    if path.read_bytes()!=(ROOT/reference).read_bytes():
        raise ValueError("Mismatch in "+reference)
    print("Matched",reference,flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cores",type=Path,help="Existing cores.bin from census-49")
    parser.add_argument("--jobs",type=int,default=6)
    parser.add_argument("--witnesses-only",action="store_true")
    args = parser.parse_args()
    if not 1<=args.jobs<=64:
        parser.error("Use 1 to 64 workers")
    with tempfile.TemporaryDirectory() as path:
        tmp=Path(path)
        source=ROOT/"exceptions.txt"
        if not args.witnesses_only:
            if sys.byteorder!="little":
                parser.error("Use a little-endian host")
            data=args.cores.resolve() if args.cores else build_census(tmp,args.jobs)
            h=hashlib.sha256()
            with data.open("rb") as f:
                for block in iter(lambda: f.read(1<<20),b""):
                    h.update(block)
            if h.hexdigest()!=DIGEST:
                raise ValueError("Unexpected cores.bin digest")
            compile_cpp(ROOT/"window.cpp",tmp/"window")
            source=tmp/"exceptions.txt"
            with (tmp/"window.txt").open("w") as out:
                subprocess.run([str(tmp/"window"),"44","49",str(args.jobs),"0",str(data),str(source)],
                               stdout=out,check=True)
            same(tmp/"window.txt","window.txt")
            same(source,"exceptions.txt")
        with (tmp/"witnesses.txt").open("w") as out:
            subprocess.run([sys.executable,"-B",str(ROOT/"certificates.py"),str(source),
                            str(tmp/"Table28.lean")],stdout=out,check=True)
        same(tmp/"witnesses.txt","witnesses.txt")
        same(tmp/"Table28.lean","Table28.lean")

if __name__=="__main__":
    main()
