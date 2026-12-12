"""Reproduce the external checks of TwoContacts.Coverage on the seven graph codes."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
DIGEST = "719f8ca129f07ca8dcb98719962183f19ae4697f2580a64fa9eacedbbae38d78"
EXPECTED = [[0,91,1065,104,1226],[1,83,99,2,4],[2,90,460,4,8],[3,82,2,0,0],
            [4,83,91,1,2],[5,75,5,0,0],[6,75,0,0,0]]

def check(rows, patterns):
    seen = set()
    counts = [[i, m, 0, 0, 0] for i,m,*_ in EXPECTED]
    for line in rows:
        fields = line.split()
        j = int(fields[0])
        t = tuple(map(int, fields[1:8]))
        contacts = [tuple(map(int, pair.split(b":"))) for pair in fields[8:]]
        if (j,t) in seen or len(t)!=7 or tuple(sorted(t))!=t:
            raise ValueError("Invalid or duplicate profile")
        if sorted(set(contacts))!=contacts:
            raise ValueError("Invalid contact order")
        seen.add((j,t))
        counts[j][2] += 1
        counts[j][3] += bool(contacts)
        counts[j][4] += len(contacts)
        if not any(all(any((u & m)==u for m in group) for u,_ in contacts)
                   for group in patterns[j]):
            raise ValueError("No common group for " + line.decode())
    if counts!=EXPECTED:
        raise ValueError(counts)

def main():
    data = (ROOT/"seventeen.txt").read_bytes()
    if hashlib.sha256(data).hexdigest() != "2664af71b137b4c49722c4d5f9b42ddda4cbc13a41869929bc8b9dfa0851312a":
        raise ValueError("The labelled graphs changed")
    patterns = json.loads((ROOT/"patterns.json").read_text())
    first = None
    with tempfile.TemporaryDirectory() as tmp:
        for name in ("subsets","sets"):
            exe = Path(tmp)/name
            subprocess.run([os.environ.get("CXX","c++"), "-std=c++17", "-Wall", "-Wextra", "-O3",
                            str(ROOT/(name+".cpp")), "-o", str(exe)],check=True)
            out = subprocess.run([str(exe)],input=data,capture_output=True,check=True)
            stats = [list(map(int,line.split())) for line in out.stderr.splitlines()]
            if stats!=EXPECTED:
                raise ValueError(stats)
            rows = sorted(out.stdout.splitlines(keepends=True))
            check(rows,patterns)
            digest = hashlib.sha256(b"".join(rows)).hexdigest()
            if digest!=DIGEST or (first is not None and first!=rows):
                raise ValueError("Output mismatch")
            first = rows
            print(name,digest)
    print("graph  maximal_rows  profiles  live_profiles  contacts")
    for row in EXPECTED:
        print(*row)
    print("All 1722 profiles agree. All 1240 contacts covered. No compatible pair.")
    print("This external check supplies evidence for Coverage. It is not a Lean proof.")

if __name__=="__main__":
    main()
