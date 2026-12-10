"""Check the 191 triangle-free graphs on 22 vertices with independence number at most six.

Usage: python3 degree_five.py r37_22.g6
Input: https://users.cecs.anu.edu.au/~bdm/data/r37_22.g6
"""
from hashlib import sha256
from pathlib import Path
import sys

def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low

def check_seed(code):
    if len(code) != 40 or code[0] != "U" or not all(63 <= ord(c) <= 126 for c in code):
        raise ValueError("Invalid encoding of a 22-vertex graph")
    adjacency = [0] * 22
    bits = [((ord(c) - 63) >> j) & 1 for c in code[1:] for j in reversed(range(6))]
    for j in range(22):
        for i in range(j):
            if bits[j*(j-1)//2+i]:
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i
    for i, neighbors in enumerate(adjacency):
        if any(neighbors & adjacency[j] for j in indices(neighbors)):
            raise ValueError("Triangle in catalogue graph")
    families = [[0]]
    for size in range(1, 8):
        new = []
        for old in families[-1]:
            for j in range(old.bit_length(),22):
                if not (adjacency[j] & old):
                    new.append(old | (1 << j))
        families.append(new)
    if families[7]:
        raise ValueError("Independent set of size seven in catalogue graph")
    six = families[6]
    maximal = []
    for family in families[:7]:
        for independent in family:
            if all((independent & (1 << j)) or (independent & adjacency[j]) for j in range(22)):
                maximal.append(independent)
    missed = [sum(1 << j for j, s in enumerate(six) if not s & m) for m in maximal]
    if 0 in missed:
        raise ValueError("A compatible repeated neighborhood would require separate handling")
    # Two potential neighborhoods can be used together only if there is no common missed six-set.
    compatible = [0] * len(maximal)
    for j, mask in enumerate(missed):
        for i in range(j):
            if not mask & missed[i]:
                compatible[i] |= 1 << j
    counts = [0] * 6
    def extend(available, size):
        counts[size] += 1
        if size == 5:
            raise ValueError("Five mutually compatible neighborhoods found")
        while available:
            low = available & -available
            available ^= low
            extend(available & compatible[low.bit_length()-1], size+1)
    extend((1 << len(maximal))-1,0)
    return counts, len(six)

def main(path):
    data = Path(path).read_text(encoding="ascii").splitlines()
    data = [s.strip() for s in data if s.strip()]
    digest = sha256(("\n".join(data)+"\n").encode("ascii")).hexdigest()
    if digest != "228d886ee01b3003d90c768af57804954f7adccbca901a3eeb3c69ccc020e8c5":
        raise ValueError("The graph6 records differ from the published 191-graph input")
    if len(set(data)) != 191 or len(data) != 191:
        raise ValueError("Unexpected catalogue count")
    totals = [0] * 6
    sixes = 0
    for graph in data:
        counts, six = check_seed(graph)
        totals = [x+y for x,y in zip(totals,counts)]
        sixes += six
    if totals != [191,43153,763249,205340,1926,0] or sixes != 41213:
        raise ValueError("Unexpected verification totals")
    print("Neighborhood families of size zero through five:", totals)
    print("Independent sets of size six:", sixes)

if __name__ == "__main__":
    main(sys.argv[1])
