"""Verify every prefix tree from row masks alone without calling a SAT solver."""
from itertools import combinations
from pathlib import Path
import struct
import sys
def verify_case(rows, record):
    if len(rows)!=21 or any(not 2<=bin(r).count('1')<=7 or not 0<r<128 for r in rows):
        raise ValueError('bad support')
    edges=list(combinations(range(21),2))
    open_edges=frozenset((i,j) for i,j in edges if rows[i]&rows[j]==0)
    def visit(at, allowed, present):
        selected=[i for i in range(21) if record[at] & (1<<i)]
        if record[at]>=1<<21:raise ValueError('invalid vertex')
        at+=1
        union=0
        for i in selected:union |= rows[i]
        if len(selected)<=bin(union).count('1'):raise ValueError('insufficient Hall deficiency')
        pairs=list(combinations(selected,2))
        if any(e in present for e in pairs):raise ValueError('chosen vertices already adjacent')
        for pair in pairs:
            if pair not in allowed:continue
            u,v=pair
            allowed=allowed-{pair}
            new_present=present|{pair}
            # Forbid an undecided edge precisely when it would complete a triangle.
            remaining=frozenset((i,j) for i,j in allowed if not any(
                (min(i,k),max(i,k)) in new_present and (min(j,k),max(j,k)) in new_present
                for k in (u,v) if k not in (i,j)))
            at=visit(at,remaining,new_present)
        return at
    if visit(0,open_edges,frozenset())!=len(record):raise ValueError('trailing certificate nodes')
def main(root):
    for directory in sorted(root.glob('p[0-9]*')):
        if not directory.is_dir():continue
        values=iter(struct.iter_unpack('<I',(directory/'trees.bin').read_bytes()))
        n=nodes=0
        for row in (directory/'instances.txt').read_text().splitlines():
            length=next(values)[0];record=[next(values)[0] for _ in range(length)]
            verify_case(tuple(map(int,row.split())),record);n+=1;nodes+=length
        if next(values,None) is not None:raise ValueError('extra tree')
        print(directory.name,n,nodes,flush=True)
if __name__=='__main__':main(Path(sys.argv[1]))
