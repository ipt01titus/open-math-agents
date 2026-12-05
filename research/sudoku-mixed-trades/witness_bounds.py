from count import BITS, coefficients, data, pack, rows, LEVELS
from collections import defaultdict
from pathlib import Path
import sys


def count(w):
    base,_,_,weights,_,_ = data(w)
    marked = {(int(line[0]),int(line[1])):list(map(int,line[2:])) for line in rows(w/'low.txt')}
    assert len(marked)==44*109
    bins = defaultdict(list)
    for line in rows(w/'local27.txt'):
        a,h,same,_,*v = map(int,line)
        if h==108: native=v
        # The threshold group for each swap is assigned after the class is read.
        bins[a].append((h,same,v[9]))
    basis=[]
    for a in range(44):
        ref = bins[a][-1][2]
        for q in range(LEVELS):
            eligible = [marked[a,h] for h,same,x in bins[a] if h!=108 and not same and LEVELS*x>=q*ref]
            basis.append([min(v) for v in zip(*eligible)] if eligible else [0]*112)
        basis.append(marked[a,108])
    # Each entry now carries clue size and number of nonlocal clues. In the
    # compressed boxes use a separate ordering in each stratum of these two ranks.
    p = [[pack(b[28*d:28*(d+1)]) for d in range(4)] for b in basis]
    cum = [0,0,0]
    for total in range(4):
        # The full set of ordered splits is symmetric, so the sorted band class
        # triples output by the transfer calculation may be used directly.
        summed = 0
        for d in range(total+1):
            partial = defaultdict(int)
            for (i,j,k),v in weights.items():
                partial[j,k] += v*p[i][d]
            for e in range(total-d+1):
                f = total-d-e
                summed += sum(n*p[j][e]*p[k][f] for (j,k),n in partial.items())
        poly = coefficients(summed)
        cum[0]+=sum(poly[17:])
        cum[1]+=sum(poly[23:31])
        cum[2]+=sum(poly[21:23])+sum(poly[31:51])
        print('witness',total,*cum,flush=True)
    print('outer_both_axes',2*cum[2],25*10**33-2*cum[2])


if __name__=='__main__':
    count(Path(sys.argv[1]))
