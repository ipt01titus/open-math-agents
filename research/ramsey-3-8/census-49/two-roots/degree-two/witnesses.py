"""Generate witness hints for the kernel. The input need not be trusted."""
import json
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent

def witnesses(g, groups):
    todo = {a | b for group in groups for a in group for b in group}
    stable = {s: sum(1<<i for i in s) for s in combinations(range(17),5)
              if all((g[i] >> j) & 1 == 0 for i,j in combinations(s,2))}
    result = []
    while todo:
        s = max(stable, key=lambda a: sum((stable[a] & k) == 0 for k in todo))
        unmet = {k for k in todo if k & stable[s]}
        if unmet == todo:
            raise ValueError("No common independent five")
        result.append(list(s))
        todo = unmet
    return result

def generate(directory):
    graphs = [list(map(int, line.split())) for line in (ROOT/"seventeen.txt").read_text().splitlines()]
    pats = json.loads((ROOT/"patterns.json").read_text())
    hints = [witnesses(g,p) for g,p in zip(graphs,pats)]
    text = ["import Projection", "", "/-! Finite contact bounds and five-set witnesses. -/",
            "namespace TwoContacts",
            "def groups : Array (List (List Nat)) := #" + json.dumps(pats),
            "def hints : Array (List (List X)) := #" + json.dumps(hints),
            "end TwoContacts"]
    (directory/"Hints.lean").write_text("\n".join(text)+"\n")
    print("Five-set witnesses per graph", list(map(len,hints)))

if __name__ == "__main__":
    generate(Path(sys.argv[1]))
