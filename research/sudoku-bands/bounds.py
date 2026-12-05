"""Combine small exact enumerations. Counts are integers or rational numbers."""
from collections import defaultdict
from itertools import combinations_with_replacement, permutations
from math import factorial
from pathlib import Path
import sys

import numpy as np


def lines(path):
    return [line.split() for line in path.read_text().splitlines()]


def read_geometry(directory):
    local = lines(directory / "local.txt")
    groups = [[] for _ in range(44)]
    geometry = [-1] * 416
    fills = [0] * 416
    for a, i, n in lines(directory / "fills.txt"):
        a, i, n = int(a), int(i), int(n)
        assert geometry[i] == -1
        groups[a].append(i)
        geometry[i], fills[i] = a, n
    assert min(geometry) >= 0
    multiplicity = []
    sizes = [sum(fills[i] for i in group) for group in groups]
    for group, size in zip(groups, sizes):
        labelled = factorial(9) * sum(int(local[i][1]) for i in group)
        n, remainder = divmod(labelled, size)
        assert not remainder
        multiplicity.append(n)
    tensor = {}
    for row in lines(directory / "triples.txt"):
        a, b, c, n = map(int, row)
        tensor[a, b, c] = n * multiplicity[a]
    assert all(tensor[b, a, c] == n == tensor[c, b, a]
               for (a, b, c), n in tensor.items())
    grids = sum(n * sizes[a] * sizes[b] * sizes[c] for (a, b, c), n in tensor.items())
    assert grids == 6_670_903_752_021_072_936_960
    return local, groups, geometry, fills, tensor


SCALE = 10**7


def marginals(directory):
    # For each native band keep only segment profiles that contain a local basis.
    eligible = np.fromfile(directory / "eligible.bin", dtype=np.uint8).reshape(416, 19684)
    types = eligible[:, 0]
    eligible = eligible[:, 1:].astype(bool)
    strong = lines(directory / "strong.txt")
    weights = np.array([sum(q // (3**i) % 3 for i in range(9)) for q in range(19683)])
    raw = np.fromfile(directory / "boxes.bin", dtype=np.uint16).reshape(2, 502, 19685)
    # Policy 0 is the band that forces itself. Policies 1..8 use 0..7 singles.
    result = np.zeros((416, 9, 19), dtype=np.int64)
    for t, rows in enumerate(raw):
        assert len(set(map(int, rows[:, 0]))) == 502
        families = {0: (np.fromfile(directory / f"profile{t}.bin", dtype=np.uint16), int(strong[t][1]))}
        for h in range(8):
            family = rows[[int(row[0]).bit_count() == h and row[1] > 0 for row in rows]]
            if len(family):
                mass = np.minimum(family[:, 2:], family[:, 1:2]).sum(axis=0, dtype=np.int64)
                families[h+1] = mass, sum(map(int, family[:, 1]))
        common = set(range(9)) - set(families)
        for policy in common:
            # The self-forcing policy works with a known neighbour as well.
            families[policy] = families[0]
        for policy, (num, den) in families.items():
            ratios = (SCALE * num.astype(np.int64) + den-1) // den
            for k in range(19):
                at_size = weights == k
                indices = np.flatnonzero(types == t)
                best = np.where(eligible[indices][:, at_size], ratios[at_size], 0).max(axis=1)
                result[indices, policy, k] = best
    return result


def lower(directory, local, geometry, fills, tensor):
    hist = np.array([list(map(int, row[5:])) for row in local],dtype=int)
    assert hist[:,:2].sum()+hist[:,10:].sum()==0
    profiles, category = np.unique(marginals(directory), axis=0, return_inverse=True)
    # For a fixed i, the right band can have any j>=17-r-i. Its right-to-left
    # maximum is a safe upper bound even when a new local basis appears at j.
    envelope = np.maximum.accumulate(profiles[:,:,::-1],axis=2)[:,:,::-1]
    count = len(profiles)
    covers = []
    for r in range(2,10):
        best = np.full((count,count), 8*SCALE**2, dtype=np.int64)
        for h in range(1,9):
            worst = np.zeros((9,count,count),dtype=np.int64)
            for i in range(19):
                j = max(0,17-r-i)
                left = profiles[:,0,i,None] * envelope[None,:,h,j]
                right = profiles[:,h,i,None] * envelope[None,:,0,j]
                for w in range(9):
                    np.maximum(worst[w], w*left+(8-w)*right, out=worst[w])
            np.minimum(best,worst.min(axis=0),out=best)
        # Reversing the use of the envelope gives a second valid inequality.
        best = np.minimum(best,best.T)
        assert np.all(best>0)
        covers.append((8*SCALE**2 + best-1)//best)
    with (directory / "lower_input.txt").open("w") as out:
        print(count,len(tensor),file=out)
        for (a,b,c),n in tensor.items():
            print(a,b,c,n,file=out)
        for i in range(416):
            print(geometry[i],fills[i],category[i],*hist[i,2:10],file=out)
        for layer in covers:
            np.savetxt(out,layer,fmt="%d")


def upper(directory, local, groups, fills, tensor, limit):
    source = lines(directory / "redundancy.txt")
    assert len(source) == len(local) == 416
    by_class = []
    # Pack clue-count polynomials in base 2^160. Even the product sum
    # counts at most (number of grids) * 2^81 < 2^154, so no digit carries.
    bits = 160
    for d in range(limit+1):
        packed = []
        for i, line in enumerate(source):
            assert line[0] == local[i][0] and len(line) == 1+28*(limit+1)
            row = list(map(int, line[1+28*d:1+28*(d+1)]))
            if d == 0:
                assert row == list(map(int, local[i][5:]))
            packed.append(sum(x << (bits*k) for k, x in enumerate(row)))
        by_class.append([sum(fills[i]*packed[i] for i in group) for group in groups])
    # Symmetry permits using the same contraction for any first factor.
    contractions = {}
    mask = (1 << bits) - 1
    cumulative = [0, 0, 0]
    for total in range(limit+1):
        polynomial = 0
        for u, v, z in combinations_with_replacement(range(total+1), 3):
            if u+v+z != total:
                continue
            if u not in contractions:
                grouped = defaultdict(int)
                for (a, b, c), n in tensor.items():
                    grouped[b, c] += n * by_class[u][a]
                contractions[u] = grouped
            multiplicity = len(set(permutations((u,v,z))))
            polynomial += multiplicity * sum(n * by_class[v][b] * by_class[z][c]
                      for (b, c), n in contractions[u].items())
        coefficients = [(polynomial >> (bits*k)) & mask for k in range(82)]
        assert polynomial >> (bits*82) == 0
        stats = [sum(coefficients[17:]), sum(coefficients[23:31]),
                 sum(coefficients[21:23]) + sum(coefficients[31:51])]
        cumulative = [a+b for a, b in zip(cumulative, stats)]
        print("cross", total, *cumulative, flush=True)


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    local, groups, geometry, fills, tensor = read_geometry(directory)
    if sys.argv[2] == "lower":
        lower(directory, local, geometry, fills, tensor)
    else:
        upper(directory, local, groups, fills, tensor, int(sys.argv[2]))
