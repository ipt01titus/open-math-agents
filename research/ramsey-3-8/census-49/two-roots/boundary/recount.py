"""Optional external census check. Pass an existing cores.bin or rebuild it in scratch."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DIGEST = "54fc6849e6dd8676bad9892669d2af9f6c430968ba2b5fef7a4c3fdf8dd7d83f"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file",nargs="?",type=Path)
    parser.add_argument("--jobs",type=int,default=4)
    args = parser.parse_args()
    if sys.byteorder != "little" or not 1 <= args.jobs <= 64:
        parser.error("Use a little-endian host and 1 to 64 threads")
    with tempfile.TemporaryDirectory() as scratch:
        d = Path(scratch)
        f = args.file
        if f is None:
            spec = importlib.util.spec_from_file_location("two_roots", HERE.parent/"replay.py")
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            module.replay(d,str(args.jobs))
            f = d/"cores.bin"
        digest = hashlib.sha256()
        with f.open("rb") as source:
            for block in iter(lambda:source.read(1<<20),b""):
                digest.update(block)
        if digest.hexdigest()!=DIGEST:
            raise ValueError("Input differs from the two-root catalogue")
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",str(HERE/"audit.cpp"),
                        "-o",str(d/"audit")],check=True)
        result=subprocess.check_output([str(d/"audit"),str(f)])
        if result!=(HERE/"counts.txt").read_bytes():
            raise ValueError("Frequency table or boundary graphs changed")
        print("Reproduced counts.txt including the five boundary graphs.")

if __name__=="__main__":
    main()
