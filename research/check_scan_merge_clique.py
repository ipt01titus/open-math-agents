"""Test actual transition tables independently against the definition of a colored clique."""
from itertools import combinations, product
from random import Random
from scan_merge_clique import compile_clique, LEFT_SWAP, RIGHT_SWAP, COMPARE_END

rng = Random(197211)
tests = valid_choices = yes_graphs = no_graphs = arbitrary_words = 0


def verify(classes, edges, exhaustive=False, pattern=None):
    global tests, valid_choices, yes_graphs, no_graphs, arbitrary_words
    pattern = tuple(combinations(range(len(classes)),2)) if pattern is None else tuple(pattern)
    a,b,gs,copies = compile_clique(classes,edges,pattern)
    n = len(a.layers)
    k = len(classes)
    assert sorted(i for i,_ in b.layers) == list(range(n))
    assert sum(any(len(set(f))==2 for f in cols) for _,cols in a.layers) == 4*len(pattern)
    assert all(f in ((0,1,2), LEFT_SWAP, RIGHT_SWAP, COMPARE_END)
               for _,cols in a.layers for f in cols)
    found = False
    groups = list(gs)
    for choice in product(*(range(len(gs[g])) for g in groups)):
        ranks = dict(zip(groups,choice))
        word = [rng.randrange(2) for _ in range(n)]
        for (g,j), coords in copies.items():
            for i in coords:
                word[i] = int(j >= ranks[g])
        assert b.accepts(word)
        compatible = all(gs[i,j][ranks[i,j]] == (ranks[(i,)],ranks[(j,)])
                         for i,j in pattern)
        assert a.accepts(word) == compatible
        found |= compatible
        valid_choices += 1
    reference = any(all((i,vertices[i],j,vertices[j]) in edges for i,j in pattern)
                    for vertices in product(*(range(nc) for nc in classes)))
    assert found == reference
    yes_graphs += found
    no_graphs += not found
    tests += 1
    probe = product((0,1), repeat=n) if exhaustive else (
        tuple(rng.randrange(2) for _ in range(n)) for _ in range(10))
    for word in probe:
        ok = True
        for g, options in gs.items():
            bits = [word[copies[g,j][0]] for j in range(len(options))]
            ok &= bool(bits) and bits[-1] == 1 and bits == sorted(bits)
            ok &= all(word[pos] == bits[j] for j in range(len(options)) for pos in copies[g,j])
        assert b.accepts(word) == ok
        if a.accepts(word) and b.accepts(word):
            assert reference
        arbitrary_words += 1


verify((),set(),True)
verify((0,),set(),True)
verify((2,),set(),True)
verify((1,1),set(),True)
verify((1,1),{(0,0,1,0)},True)
classes = (1,2,2)
edges = [(i,u,j,v) for i,j in combinations(range(3),2)
         for u in range(classes[i]) for v in range(classes[j])]
for mask in range(1<<len(edges)):
    verify(classes,{edge for i,edge in enumerate(edges) if mask>>i & 1})
for _ in range(60):
    classes = (2,2,2)
    edges = {(i,u,j,v) for i,j in combinations(range(3),2) for u in range(2) for v in range(2)
             if rng.randrange(3)}
    verify(classes,edges)
# Every 4-color pattern on singleton classes, including K4 (cubic).
for pattern_mask in range(64):
    pairs = tuple(combinations(range(4),2))
    pattern = tuple(pair for j,pair in enumerate(pairs) if (pattern_mask>>j)&1)
    for edge_mask in range(64):
        edges = {(i,0,j,0) for z,(i,j) in enumerate(pairs) if (edge_mask>>z)&1}
        verify((1,1,1,1),edges,pattern=pattern)
# Sparse cubic pattern with nontrivial domains. Explicit yes and no instances.
pattern = tuple((i,j) for i in range(3) for j in range(3,6))
edge_choices = {(i,u,j,v) for i,j in pattern for u in range(2) for v in range(2) if u==v}
verify((2,)*6,edge_choices,pattern=pattern)
verify((2,)*6,{e for e in edge_choices if (e[0],e[2]) != pattern[0]},pattern=pattern)
print(f'{tests} colored graphs ({yes_graphs} yes, {no_graphs} no), '
      f'{valid_choices} group selections and {arbitrary_words} arbitrary words checked.')
