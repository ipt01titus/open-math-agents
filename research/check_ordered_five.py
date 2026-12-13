"""Exhaustive finite checks for section 5 of PNPNandOrderedProducts.md.

Python 3, no external packages. Run without -O. The mixing and subword
estimates are mathematical arguments and are not certified by this check.
"""

from collections import Counter
from itertools import permutations

if not __debug__:
    raise RuntimeError("Run without -O to execute assertions")

perms = list(permutations(range(5)))
number = {g: i for i, g in enumerate(perms)}
S = frozenset(number.values())
A = frozenset(i for g, i in number.items()
              if sum(g[j] > g[k] for k in range(5) for j in range(k)) % 2 == 0)
assert len(S) == 120 and len(A) == 60
assert perms[0] == tuple(range(5))
mul = [[number[tuple(g[x] for x in h)] for h in perms] for g in perms]
inv = [row.index(0) for row in mul]


def conjugate(g, h):
    return mul[mul[g][h]][inv[g]]


def closure(gens):
    seen, queue = {0}, [0]
    for g in queue:
        for h in gens:
            t = mul[g][h]
            if t not in seen:
                seen.add(t)
                queue.append(t)
    return frozenset(seen)


def subgroups():
    # H and g generate the same extension as H and h*g for any h in H.
    seen = {closure(())}
    queue = [(closure(()), ())]
    for H, gens in queue:
        yield H
        rest = set(S - H)
        while rest:
            g = min(rest)
            rest.difference_update(mul[h][g] for h in H)
            K = closure(gens + (g,))
            if K not in seen:
                seen.add(K)
                queue.append((K, gens + (g,)))


commutators = {mul[conjugate(g, h)][inv[h]] for g in A for h in A}
assert commutators == A
affine = frozenset(number[tuple((a*x+b) % 5 for x in range(5))]
                   for a in range(1, 5) for b in range(5))
shift = number[(1, 2, 3, 4, 0)]
translations = closure((shift,))
assert len(affine) == 20
assert affine == {g for g in S if conjugate(g, shift) in translations}
conjugates = {frozenset(conjugate(g, h) for h in affine) for g in S}
assert len(conjugates) == 6

counts = Counter()
for H in subgroups():
    if A <= H:
        assert H in (A, S)
        counts["contains A5"] += 1
    elif len({perms[g][0] for g in H}) == 5:
        assert any(H <= K for K in conjugates)
        counts["transitive inside an affine conjugate"] += 1
    elif any(all(perms[g][i] == i for g in H) for i in range(5)):
        counts["has a fixed point"] += 1
    else:
        assert sorted({len({perms[g][i] for g in H}) for i in range(5)}) == [2, 3]
        counts["orbits 2 and 3"] += 1

assert sum(counts.values()) == 156
print("Distinct commutators in A5 =", len(commutators))
print("Subgroups of S5 =", sum(counts.values()))
for key, value in sorted(counts.items()):
    print(key, "=", value)
