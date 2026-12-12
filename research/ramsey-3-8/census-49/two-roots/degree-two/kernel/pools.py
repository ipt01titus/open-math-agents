from pathlib import Path
import sys
if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)

def pack(xs,b):
    return hex(sum(x<<(b*i) for i,x in enumerate(xs)))
def word(xs):return sum(1<<x for x in xs)
def verts(n):return [v for v in range(17) if n>>v&1]
graphs=[list(map(int,l.split())) for l in open('seventeen.txt')]
books=[list(map(int,l.split())) for l in open('books.txt')]
header="""import Pool
import Tables

/-! Generated row and incidence certificates. -/
namespace TwoContacts.Kernel
open RamseyCensus
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""
def pool(i,g):
    masks=[v&131071 for v in books[i]]
    rows=[m for m in masks if all(m&(v|(1<<j)) for j,v in enumerate(g))]
    moves=[next(k for k,a in enumerate(rows) if not ((m&~g[j]|(1<<j))&~a)) for m in rows for j in range(17)]
    cols=[word(i for i,m in enumerate(rows) if m>>j&1) for j in range(17)]
    hit=[word(i for i,m in enumerate(rows) if m&s) for s in masks]
    n=len(rows)
    print(i,n,len(masks))
    return f"""def pool{i} : Pool := ⟨{n},{pack(rows,17)},{pack(moves,7)},{pack(cols,n)},{pack(hit,n)}⟩
theorem val{i} : Valid seven[{i}] d{i} pool{i} :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
#print axioms val{i}
"""
if __name__=="__main__":
    for j in range(3):
        data=header+''.join(pool(i,g) for i,g in enumerate(graphs) if i%3==j)
        Path(f'Pools{j}.lean').write_text(data+'end TwoContacts.Kernel\n')
