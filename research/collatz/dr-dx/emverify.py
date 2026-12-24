"""Reproduce the two constructions, union argument and density bounds exactly.
Run with no arguments to recompute. Pass --logs to validate the stored counts.
"""
from pathlib import Path
from fractions import Fraction as Q
import sys
from emcount import dp
from emcheck import audit
from ekcount import intervals,F
def check(mode):
    if '--logs' in sys.argv:
        rows=[tuple(map(int,t.split()[6:])) for t in Path("EMchecks.txt").read_text().splitlines() if t.startswith("192 "+mode+" ")]
        assert len(rows)==1
        h,w,u=rows[0]
    else:
        v=list(dp(7,192,mode))[1:]
        assert v==list(audit(7,192,mode))
        for i,h,w,u in v: print(i,mode,*intervals(h,w,u),h,w,u,flush=True)
    assert h+w+u==2**188
    return h,w,u

def bounds(q):
    h,w,u=q
    return 1-F*(w+u)/2**188,1-F*w/2**188

if __name__=="__main__":
    lo,un,up=[check(m) for m in ['lower','union','upper']]
    old=[tuple(map(int,t.split()[6:])) for t in Path('ELchecks.txt').read_text().splitlines() if t.startswith('192 1 ')]
    assert len(old)==1 and sum(old[0])==2**188
    A=bounds(lo)[0]
    B=bounds(up)[1]
    G=bounds(un)[0]-bounds(old[0])[1]
    assert G>0 and A<B
    print('outward bounds scaled by 10^12',int(A*10**12),-((-B*10**12)//1))
    print('extra share at least',G,'or',int(G*10**12),'units of 10^-12')
