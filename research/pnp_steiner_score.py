"""Sharp exact-one score ceiling and equality witness for Steiner triple systems."""
from collections import Counter
from itertools import combinations


def analyze(rows):
    """Points are hashable labels. Return the ceiling, its exact multiplicity and one witness.

    For a full-rank system the ceiling is unattainable. The exact optimum below it
    is not determined by the binary rank alone in this routine.
    """
    rows = [tuple(row) for row in rows]
    if any(len(row) != 3 or len(set(row)) != 3 for row in rows):
        raise ValueError("each block must have three distinct points")
    points = list(dict.fromkeys(point for row in rows for point in row))
    n = len(points)
    counts = Counter(frozenset(pair) for row in rows for pair in combinations(row, 2))
    if n < 7 or len(counts) != n*(n-1)//2 or any(count != 1 for count in counts.values()):
        raise ValueError("require a Steiner triple system on at least seven points")
    r = (n-1)//2
    index = {x:i for i,x in enumerate(points)}
    basis = {}
    for row in rows:
        mask = sum(1 << index[p] for p in row)
        while mask:
            i = mask.bit_length()-1
            if i not in basis:
                basis[i] = mask
                break
            mask ^= basis[i]
    nullity = n-len(basis)
    ceiling = r*(r+1)//2
    witness = None
    if nullity:
        free = next(i for i in range(n) if i not in basis)
        word = 1 << free
        for pivot, equation in sorted(basis.items()):
            if bin(word & equation).count("1") % 2:
                word |= 1 << pivot
        witness = frozenset(x for x in points if not word & (1 << index[x]))
    return {"points":n, "blocks":len(rows), "degree":r, "rank":len(basis),
            "ceiling":ceiling, "ceiling_witnesses":(1 << nullity)-1, "witness":witness}


def projective(dimension):
    if dimension < 3:
        raise ValueError("dimension must be at least three")
    return [(u,v,u^v) for u,v in combinations(range(1,1 << dimension),2) if v < u^v]


# Four Pasch trades. Replace every listed block with its complement in the six-point support.
TRADES = (
    ((2,4,6),(2,5,7),(3,4,7),(3,5,6)),
    ((1,8,9),(1,12,13),(4,8,12),(4,9,13)),
    ((1,2,3),(1,10,11),(2,8,10),(3,8,11)),
    ((5,8,13),(5,10,15),(7,8,15),(7,10,13)),
)


def trade(blocks, old):
    blocks = set(map(frozenset, blocks))
    old = set(map(frozenset, old))
    support = frozenset().union(*old)
    new = {support-row for row in old}
    if not old <= blocks or len(support) != 6 or new & blocks:
        raise ValueError("invalid Pasch trade")
    return sorted(tuple(sorted(b)) for b in (blocks-old)|new)


def best_on_15(rows):
    """Independent exhaustive oracle over all 32,768 assignments to integer IDs 1..15."""
    masks = [sum(1 << (x-1) for x in row) for row in rows]
    best, winners = -1, []
    for word in range(1 << 15):
        score = 0
        for row in masks:
            selected = word & row
            if selected and selected & (selected-1) == 0:
                score += 1
        if score > best:
            best, winners = score, [word]
        elif score == best:
            winners.append(word)
    return best, winners


def signed_partial_bound(rows):
    """Return a certified score ceiling, or None outside the signed partial-design domain.

    IDs are nonzero signed integers. A domain check recovers variable switches that
    make every row either all positive or all negative. No completion is required.
    """
    graph = {}
    seen_pairs = set()
    for row in rows:
        names = [abs(lit) for lit in row]
        if len(names) != 3 or 0 in names or len(set(names)) != 3:
            return None
        for a,b in combinations(names,2):
            pair = frozenset((a,b))
            if pair in seen_pairs:
                return None
            seen_pairs.add(pair)
        for x in names:
            graph.setdefault(x,[])
        for lit in row[1:]:
            a,b = names[0],abs(lit)
            parity = (row[0] < 0) != (lit < 0)
            graph[a].append((b,parity))
            graph[b].append((a,parity))
    switches = {}
    for start in graph:
        if start in switches:
            continue
        switches[start] = False
        stack = [start]
        while stack:
            a = stack.pop()
            for b,parity in graph[a]:
                expected = switches[a] ^ parity
                if b not in switches:
                    switches[b] = expected
                    stack.append(b)
                elif switches[b] != expected:
                    return None
    return {"ceiling":len(graph)**2//8, "switches":switches}


if __name__ == "__main__":
    rows = projective(4)
    for i in range(len(TRADES)+1):
        info = analyze(rows)
        best,winners = best_on_15(rows)
        witness = [x for x in range(1,16) if winners[0] & (1 << (x-1))]
        print(i, info["rank"], best, len(winners), witness, flush=True)
        if i < len(TRADES):
            rows = trade(rows,TRADES[i])
