from pools import pack
from pathlib import Path
import sys
sys.setrecursionlimit(10000)
ops=iter(open("ops.txt"))
leaves=iter(open("proofs.txt"))
limit=180
def parse():
    row=list(map(int,next(ops).split()))
    op=row[0]
    if op==4:
        leaf=list(map(int,next(leaves).split()))
        if leaf[0]!=gi:raise ValueError("Wrong graph in leaf")
        return [4|(leaf[1]<<3)]+leaf[9:],1
    if op==0:return [0],1
    a,ha=parse()
    if op<3:
        return [(op|(row[1]<<3))]+a,ha+1
    b,hb=parse()
    if len(a)+len(b)>limit:
        if len(a)>len(b):
            a,ha=block(a,ha)
        else:
            b,hb=block(b,hb)
    return [3|(row[1]<<3)|((len(a)+1)<<10)]+a+b,max(ha,hb)+1

def block(a,h):
    i=len(blocks)
    blocks.append(a)
    return [5|(i<<3)],h+1

for gi in range(7):
    indices=[]
    op,k=map(int,next(ops).split())
    assert op==2
    data=f"""import First
import Pools{gi%3}

/-! Cases for the first row of base {gi}. -/
namespace TwoContacts.Kernel
open RamseyCensus
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""
    proof=[]
    sizes=[]
    while True:
        t=list(map(int,next(ops).split()))
        if t==[0]:break
        assert t[0]==3
        i=t[1]
        indices.append(i)
        blocks=[]
        z,h=parse()
        sizes.append(len(z)+sum(map(len,blocks)))
        bs=',\n'.join(pack(a,32) for a in blocks)
        s=f'case{gi}_{i}'
        data+=f"""def {s}B : Array Nat := #[{bs}]
def {s}Z : Nat := {pack(z,32)}
theorem {s} : Branch ⟨{gi},by decide⟩ pool{gi} {k} {i} :=
  solve_branch db{gi} val{gi} (blocks:={s}B) (z:={s}Z) (h:={h}) (by decide +kernel)
"""
        proof.append(f'  · exact {s}')
    steps='\n'.join(proof)
    data+=f"""theorem base{gi} : BaseCoverage ⟨{gi},by decide⟩ := by
  apply solve_from_list ⟨{k},by decide⟩ db{gi} val{gi} (by decide +kernel) {indices} (by decide +kernel)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with {' | '.join(['rfl']*len(indices))}
{steps}
#print axioms base{gi}
end TwoContacts.Kernel
"""
    print(gi,k,len(indices),max(sizes),sum(sizes))
    Path(f'Split{gi}.lean').write_text(data)
if next(ops,None) is not None or next(leaves,None) is not None:raise ValueError("unused data")
