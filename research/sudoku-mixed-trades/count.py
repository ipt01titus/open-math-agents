from collections import defaultdict
from pathlib import Path
from math import comb
from fractions import Fraction
import sys

BITS = 160
LEVELS = 16


def rows(path):
    with path.open() as stream:
        for line in stream:
            yield line.split()


def pack(poly):
    return sum(v << (BITS*k) for k,v in enumerate(poly))


def coefficients(value):
    result = [(value >> (BITS*k)) % (1 << BITS) for k in range(82)]
    assert value == pack(result)
    return result


def contraction(weights, basis):
    values = list(map(pack, basis))
    by_pair = defaultdict(int)
    for (a,b,c),n in weights.items():
        by_pair[b,c] += n*values[a]
    return coefficients(sum(n*values[b]*values[c] for (b,c),n in by_pair.items()))


def data(w):
    good = [list(map(int,l[1:])) for l in rows(w/'good.txt')]
    bands = list(rows(w/'bands.txt'))
    assert [l[0] for l in rows(w/'good.txt')] == [l[0] for l in bands]
    geometry = [[0]*28 for _ in range(44)]
    norm = [0]*44
    fillings = [0]*44
    for a,i,f in rows(w/'fills.txt'):
        a,i,f = map(int,(a,i,f))
        norm[a] += int(bands[i][1])*362880
        fillings[a] += f
        for k in range(28):
            geometry[a][k] += f*good[i][k]
    native = {}
    marked = defaultdict(list)
    for line in rows(w/'local27.txt'):
        a,h,same,n,*arr = map(int,line)
        assert n==fillings[a]
        if h==108:
            native[a] = arr
        elif not same:
            marked[a].append(arr)
    plain, filtered = [], []
    for a in range(44):
        u,v = native[a],geometry[a]
        assert all(0<=y<=x for x,y in zip(u,v)) and u[9]>0
        for g in range(LEVELS):
            eligible = [r for r in marked[a] if LEVELS*r[9]>=g*u[9]]
            floor = [min(vs) for vs in zip(*eligible)] if eligible else [0]*28
            plain.append(floor)
            filtered.append([max(0,f-x+y) for f,x,y in zip(floor,u,v)])
        plain.append(u)
        filtered.append(v)
    weights = {(int(a),int(b),int(c)):int(v) for a,b,c,v in rows(w/'weights.txt')}
    base = defaultdict(int)
    for a,b,c,n in rows(w/'triples.txt'):
        a,b,c,n = map(int,(a,b,c,n))
        assert not norm[a]%fillings[a]
        base[tuple(sorted((a,b,c)))] += n*(norm[a]//fillings[a])
    grids=sum(n*fillings[a]*fillings[b]*fillings[c] for (a,b,c),n in base.items())
    assert grids==6670903752021072936960
    return base, [native[c] for c in range(44)], geometry, weights, plain, filtered


def fibres(weights, frozen, variable):
    # Choose the varying band in each of the three positions. Keep the sum with
    # multiplicity three until the final division, so all arithmetic is integral.
    f = list(map(pack, frozen))
    pair_products = {}
    polynomials = defaultdict(int)
    for (a,b,c),n in weights.items():
        for u,v,w in ((a,b,c),(b,a,c),(c,a,b)):
            key = (v,w)
            if key not in pair_products:
                pair_products[key] = f[v]*f[w]
            polynomials[u] += n*pair_products[key]
    return [coefficients(sum(v*variable[u][k] for u,v in polynomials.items()))[:55]
            for k in range(28)]


def chain_bound(exact, end, lo, hi):
    total = Fraction()
    for held in range(55):
        low, high = max(0,lo-held),min(27,hi-held)
        best = {low-1: Fraction()}
        for n in range(low,high+1):
            best[n] = best[n-1] + exact[n][held]
            for start in range(low,n+1):
                largest = max(comb(27,i) for i in range(start,n+1))
                upper = Fraction(end[n][held]*largest,comb(27,n))
                best[n] = min(best[n],best[start-1]+upper)
        if high>=low:
            total += best[high]
    return total.numerator//(3*total.denominator)


def main(w):
    base,native,good,weights,plain,filtered = data(w)
    local=contraction(base,native)
    irredundant=contraction(base,good)
    cross=contraction(weights,plain)
    combined=contraction(weights,filtered)
    for k in range(82):
        assert 0<=combined[k]<=min(irredundant[k],cross[k])<=local[k]
    matrices=[6670903752021072936960*int(row[1]) for row in rows(w/'matrix.txt')]
    assert len(matrices)==82
    for k in range(23,31):
        print('layer',k,local[k],irredundant[k],cross[k],combined[k],matrices[k])
    print('central_sums',*[sum(x[23:31]) for x in (local,irredundant,cross,combined)])
    # Minimal puzzles along any chain are disjoint. Split contributions at j.
    central=min(min(cross[j],sum(combined[23:j+1]))+sum(combined[j+1:31]) for j in range(23,31))
    print('central_chain',central)
    pair = fibres(weights,filtered,filtered),fibres(weights,filtered,plain)
    print('central_fibres',chain_bound(*pair,23,30))
    print('global_fibres',chain_bound(*pair,0,81))
    print('outer_fibres',chain_bound(*pair,21,22)+chain_bound(*pair,31,50))
    print('outer_layers',sum(combined[21:23])+sum(combined[31:51]))


if __name__=='__main__':
    main(Path(sys.argv[1]))
