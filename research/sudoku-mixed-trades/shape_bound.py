from fractions import Fraction
from itertools import combinations
from math import ceil, comb
from pathlib import Path
import sys

G = 6670903752021072936960


def shapes():
    rows = [(r,s,t) for r,s in combinations(range(9),2) for t in range(9)
            if r//3==s//3 and t//3!=r//3]
    return [frozenset((i,j) for i in (r,s,t) for j in (x,y,z) if (i,j)!=(t,z))
            for r,s,t in rows for x,y,z in rows]


def example():
    grid = "534678912672195348198342567859761423426853791713924856961537284287419635345286179"
    holes = {9*r+c for r in (3,5,7) for c in (4,7,8)} - {9*7+4}
    cells = [0 if i in holes else int(d) for i,d in enumerate(grid)]
    peers = {i:{j for j in range(81) if i//9==j//9 or i%9==j%9 or
                (i//27,i%9//3)==(j//27,j%9//3)} for i in holes}
    def fill():
        if all(cells[i] for i in holes):
            return [tuple(cells)]
        choices,i = min(((set(range(1,10))-{cells[j] for j in peers[i]},i)
                         for i in holes if not cells[i]),key=lambda item:len(item[0]))
        found=[]
        for digit in choices:
            cells[i]=digit
            found.extend(fill())
        cells[i]=0
        return found
    a,b=fill()
    assert {i for i in range(81) if a[i]!=b[i]}==holes
    for j in range(9):
        for r in range(0,9,3):
            original={a[9*t+j] for t in range(r,r+3)}
            proposed={b[9*t+j] for t in range(r,r+3)}
            if j//3==2:
                original={5 if v==3 else 3 if v==5 else v for v in original}
            assert original==proposed
    return len(holes)


def report(w):
    assert example()==8
    family=shapes()
    assert len(set(family))==len(family)==2916
    _,labelled=(w/'weights.txt.incidence').read_text().split()
    incidence=int(labelled)
    maximum=3*int((w/'eight.txt.max').read_text())
    assert not incidence%len(family)
    print('eight_incidence',incidence,incidence//len(family),maximum)
    overlap=sorted((len(family[0]&s) for s in family[1:]),reverse=True)[:maximum-1]
    for k in (23,25,30):
        first=comb(73,k)
        second=first+sum(comb(65+common,k) for common in overlap)
        rejected=ceil(Fraction(incidence*first**2,second))
        print('eight_excluded',k,rejected,G*comb(81,k))


if __name__=='__main__':report(Path(sys.argv[1]))
