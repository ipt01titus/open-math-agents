"""Exact three-band rank counts by contraction, retaining the two frozen ranks."""
from collections import defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sudoku-mixed-trades'))
from count import BITS, data, fibres, pack

def table(weights, frozen, variable):
    # Kronecker packing is linear even when intermediate terms are negative.
    packed = [pack(row) for row in variable]
    first = defaultdict(int)
    for (a,b,c),weight in weights.items():
        for u,v,w in ((a,b,c),(b,a,c),(c,a,b)):
            first[v,w] += weight*packed[u]
    second = defaultdict(lambda: [0]*28)
    for (v,w),value in first.items():
        out = second[w]
        for i,n in enumerate(frozen[v]):
            if n: out[i] += n*value
    final = [[0]*28 for i in range(28)]
    for w,values in second.items():
        for i,value in enumerate(values):
            if not value: continue
            for j,n in enumerate(frozen[w]):
                if n: final[min(i,j)][max(i,j)] += n*value
    result = {}
    mask=(1<<BITS)-1
    for i in range(28):
        for j in range(i,28):
            value=final[i][j]
            arr=[(value>>(k*BITS))&mask for k in range(28)]
            assert value==pack(arr)
            for k,entry in enumerate(arr):
                result[i,j,k]=entry
    return result

def make(work,dest,exit_file):
    base,native,geom,weights,plain,filtered=data(work)
    edge_rows=[line.split() for line in exit_file.read_text().splitlines()]
    good_rows=[line.split() for line in (work/'good.txt').read_text().splitlines()]
    assert [l[0] for l in edge_rows]==[l[0] for l in good_rows]
    edge=[[0]*28 for _ in range(44)]
    for line in (work/'fills.txt').read_text().splitlines():
        c,i,f=map(int,line.split())
        for k in range(28):
            n=int(edge_rows[i][k+1])
            assert n<=(27-k)*int(good_rows[i][k+1])
            edge[c][k]+=f*n
    with dest.open('w') as stream:
        for name,W,F,var in [('point',weights,filtered,filtered),('chain',weights,filtered,plain),
                             ('exits',base,geom,edge),('twoend',weights,plain,filtered),
                             ('allend',weights,plain,plain)]:
            out=table(W,F,var)
            original=fibres(W,F,var)
            for k in range(28):
                for d in range(55):
                    assert sum(out[i,d-i,k] for i in range(28) if i<=d-i<=27)==original[k][d]
            for (i,j,k),v in out.items():
                print(name,i,j,k,v,file=stream)

if __name__=='__main__': make(*map(Path,sys.argv[1:]))
