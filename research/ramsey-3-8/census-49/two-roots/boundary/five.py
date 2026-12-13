"""Build the five checked elimination lemmas from the boundary audit."""
import itertools
from pathlib import Path

def pc(m):
    return bin(m).count('1')

def mask(xs):
    return sum(1 << x for x in xs)

def pack(xs, shift):
    assert all(0 <= n < 1 << shift for n in xs)
    return hex(sum(n << (shift*i) for i,n in enumerate(xs)))

def certificate(g):
    L = [v for v,r in enumerate(g) if pc(r)==4]
    if len(L)==5:
        return next(t for t in itertools.permutations(L) if
                    all(g[x]>>y&1 for x,y in zip(t,t[1:]+t[:1]))), None
    assert len(L)==4
    def rows(a,c):
        V=[i for i in range(20) if not ((g[a]|g[c])>>i&1)]
        return [mask(t) for t in itertools.combinations(V,6)
                if all(not(g[u]>>v&1) for u,v in itertools.combinations(t,2))]
    for a,c in itertools.combinations(L,2):
        if g[a]>>c&1:continue
        b,d=[x for x in L if x!=a and x!=c]
        assert g[a]>>b&1 and g[b]>>c&1
        rs=rows(a,c)
        qs=rows(b,d)
        if len(rs)!=30 or len(qs)>30:continue
        if not all(any(not ((r|s)&q) for q in qs) for r in rs for s in rs):continue
        qs+=qs[:1]*(30-len(qs))
        w=[next(k for k,q in enumerate(qs) if not ((r|s)&q)) for r in rs for s in rs]
        steps=[]
        for r in rs:
            for v in range(20):
                if (g[a]|g[c])>>v&1:
                    steps.append(0)
                    continue
                kept=(r & ~g[v]) | (1<<v)
                steps.append(next(j for j,t in enumerate(rs) if kept&t==kept))
        return (a,b,c), [pack(rs,20),pack(steps,5),pack(qs,20),pack(w,5)]
    raise ValueError("Failed to certify graph")

def code(gs,goal):
    for i,g in enumerate(gs):
        path,cert=certificate(g)
        arr='#['+','.join(map(str,g))+']'
        text=f"""set_option maxHeartbeats 0 in
lemma eliminate{i} {{V : Type}} [Fintype V] [DecidableEq V] (D : SimpleGraph V)
    [DecidableRel D.Adj] (f : Fin 20 ≃ V)
    (adj : ∀ x y, D.Adj (f x) (f y) ↔
      (({arr} : Array ℕ)[x.val]?.getD 0).testBit y.val = true) :
    {goal} := by
"""
        if cert is None:
            args=','.join('f '+str(x) for x in path)
            deg=','.join(f'\n    four_of_code D _ f adj {x} (by decide +kernel)' for x in path)
            edges=','.join(f'\n    (adj {x} {y}).mpr (by decide +kernel)' for x,y in zip(path,path[1:]+path[:1]))
            text+=f"  exact Or.inl ⟨{args},{deg},{edges}⟩\n"
        else:
            text+="  apply obstruct D _ f adj "+" ".join(map(str,path))+"\n    "+"\n    ".join(cert)+"\n  all_goals decide +kernel\n"
        yield arr,text

def generate():
    gs=[list(map(int,l.split()[5:])) for l in Path('counts.txt').read_text().splitlines() if l.startswith('boundary ')]
    assert len(gs)==5 and all(len(g)==20 for g in gs)
    t=Path('Patterns.lean').read_text()
    goal=t[t.index('    (∃ a b c d e,'):t.index(' := by', t.index('    (∃ a b c d e,'))].strip()
    _,proofs=zip(*code(gs,goal))
    body='\n'.join(proofs)
    Path('Examples.lean').write_text('import Patterns\n\n/-! Five eliminations using only the checked masks. -/\nnamespace Audit\nopen SimpleGraph Finset\n'+body+
            '\n'.join(f'#print axioms eliminate{i}' for i in range(5))+'\nend Audit\n')
    print('Generated five proofs in Examples.lean')
if __name__=='__main__':
    generate()
