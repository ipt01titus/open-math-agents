"""Give explicit triples for the only new calls to the 16-vertex catalogue."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys

def pc(x):
    return bin(x).count("1")

def tree(a,n):
    if n == 1:
        return f"(single {a} (by unfold Check; decide +kernel))"
    k=n//2
    return f"(join {a} {k} {n-k} {tree(a,k)} {tree(a+k,n-k)})"

def gen(src, directory):
    directory=Path(directory)
    graphs=[list(map(int,l.split())) for l in Path(src).read_text().splitlines()]
    assert len(graphs)==1091
    hints=[]
    counts=Counter()
    for pos,g in enumerate(graphs):
        d=list(map(pc,g))
        p=""
        if sum(d)==72:
            for i,j in combinations(range(16),2):
                if d[i]!=3 or d[j]!=3 or g[i]>>j&1:
                    continue
                s=(1<<i)|(1<<j)
                room=[x for x in range(16) if x not in (i,j) and not g[x]&s and d[x]==5]
                triples=[(x,y,z) for x,y,z in combinations(room,3)
                         if not (g[x]>>y&1 or g[x]>>z&1 or g[y]>>z&1)]
                if triples:
                    a,b,c=triples[0]
                    counts['ordinary']+=1
                else:
                    a,b,c={178:(1,4,6),267:(2,3,4)}[pos]
                    counts['extra']+=1
                p+=f"if i = {i} ∧ j = {j} then ![{a},{b},{c}] else "
        hints.append("(fun i j => "+p+"![0,0,0])" if p else "nilHint")
    print(counts)
    out="""import TestPair

/-! Proposed triples. Their correctness is checked separately. -/
namespace LastPair
open Finset SimpleGraph RamseyCensus Sixteen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def nilHint : V → V → Fin 3 → V := fun _ _ _ => 0
def hints : Array (V → V → Fin 3 → V) :=
  #[""" + ",\n    ".join(hints)+"""]

def Check (k : Nat) : Prop := valid (low[k]?.getD #[]) (hints[k]?.getD nilHint)
end LastPair
"""
    (directory/"PairHints.lean").write_text(out)
    out="""import PairHints

/-! Check every entry, including the two extra triples. -/
namespace LastPair
open Finset SimpleGraph RamseyCensus Sixteen
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
    def span(a,n):
        nonlocal out
        if n<=12:
            name=f"test_{a}"
            out+=f"theorem {name} : Window Check {a} {n} :=\n  {tree(a,n)}\n"
            return name
        k=n//2
        return f"(join {a} {k} {n-k} {span(a,k)} {span(a+k,n-k)})"
    tmp=span(0,len(graphs))
    out+="theorem checked : Window Check 0 low.size :=\n  "+tmp+"\n#print axioms checked\nend LastPair\n"
    (directory/"Scan.lean").write_text(out)

if __name__=="__main__":
    gen(*sys.argv[1:])
