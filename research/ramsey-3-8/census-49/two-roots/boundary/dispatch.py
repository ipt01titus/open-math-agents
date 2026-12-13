"""Collapse the two previously checked intermediate lists at order 16."""
import json
from pathlib import Path
from gen import colors, mapping

def pc(m):
    return bin(m).count("1")

def dedup(levels):
    routes,graphs,lookup=[],[],{}
    for group in levels:
        steps=[]
        for g in group:
            if sum(map(pc,g))>74:
                steps.append((9999,0))
                continue
            key,c=colors(g)
            for i,d in lookup.get(key,[]):
                p=mapping(g,graphs[i],c,d)
                if p is not None:
                    break
            else:
                i=len(graphs)
                graphs.append(g)
                lookup.setdefault(key,[]).append((i,c))
                p=list(range(16))
            assert len(set(p))==16
            assert all((g[a]>>b & 1)==(graphs[i][p[a]]>>p[b]&1) for a in range(16) for b in range(16))
            steps.append((i,sum(v<<(5*j) for j,v in enumerate(p))))
        routes.append(steps)
    return graphs,routes

def lean_repr(gs):
    return json.dumps(gs,separators=(',',':')).replace('[','#[')

def tree(lo,k,atom):
    if k==1:
        return f"(single {lo} {atom(lo)})"
    l=k//2
    return f"(join {lo} {l} {k-l} {tree(lo,l,atom)} {tree(lo+l,k-l,atom)})"

def gen():
    groups=[json.load(open(f'root{d+1}.json'))[0][d] for d in [2,3]]
    gs,tables=dedup(groups)
    print(len(gs),[len(g) for g in groups], [sum(i==9999 for i,_ in t) for t in tables])
    Path('small16.txt').write_text(''.join(' '.join(map(str,g))+'\n' for g in gs))
    s="""import Cover

/-! Relabelled degree-two and degree-three bases of order sixteen. -/
namespace Sixteen
open RamseyCensus
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""
    s+=f'def low : Array Code := {lean_repr(gs)}\n'
    for d,tab in enumerate(tables,2):
        s+=f'def tab{d} : Array (Nat × Nat) := #['+','.join(f'({i},{hex(w)})' for i,w in tab)+']\n'
    Path('Catalogue.lean').write_text(s+'end Sixteen\n')
    for d,t in enumerate(tables,2):
        s="""import Catalogue

/-! Kernel checks of the relabelling and edge-count witnesses. -/
namespace Sixteen
open RamseyCensus
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""
        src=f'rc{d+1}_{d}'
        prop=f'Migrates {src} low tab{d}'
        def emit(a,b):
            if b<=16:
                name=f'part{d}_{a}'
                body.append(f'theorem {name} : Window ({prop}) {a} {b} :=\n  '+tree(a,b,lambda _: '(by unfold Migrates; decide +kernel)')+'\n')
                return name
            k=b//2
            return f"(join {a} {k} {b-k} {emit(a,k)} {emit(a+k,b-k)})"
        body=[]
        steps=emit(0,len(t))
        s+=''.join(body)
        s+=f'theorem all{d} : Window ({prop}) 0 {src}.size :=\n  {steps}\n#print axioms all{d}\n'
        Path(f'All{d}.lean').write_text(s+'end Sixteen\n')
if __name__=='__main__':
    gen()
