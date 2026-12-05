"""Cross-check semantic masks, optima, the joint solver and the cubic graph reduction."""
from functools import lru_cache
from itertools import combinations, product
from random import Random

from check_clock_scans import Layer, Scan
from scan_majority_solver import truth_scan
from scan_fiber_backdoors import is_strong, joint_decide, minimum_single
from scan_fiber_graphs import colored_subdivision, compile_cover

rng = Random(26053)


def as_set(mask, n):
    return frozenset(i for i in range(n) if mask >> i & 1)


def direct_masks(n, truth):
    words = [x for x in range(1 << n) if truth >> x & 1]
    supports = set()
    for a,b,c in combinations(words,3):
        if not truth >> ((a & b) | (a & c) | (b & c)) & 1:
            supports.add((a ^ b) | (b ^ c))
    return {s for s in range(1 << n) if all(s & d for d in supports)}


def test_relations():
    tested = pairs = decisions = relations = 0
    for n in range(4):
        cases = []
        for truth in range(1 << (1 << n)):
            scan = truth_scan(n, truth, rng.sample(range(n), n))
            valid = direct_masks(n, truth)
            chosen = minimum_single(scan)
            for s in range(1 << n):
                assert is_strong(scan, as_set(s,n)) == (s in valid)
                tested += 1
            assert len(chosen) == min(len(as_set(s,n)) for s in valid)
            assert is_strong(scan, chosen)
            cases.append((truth, scan, valid, chosen))
            relations += 1
        for a,b in product(cases, repeat=2):
            opt = min(len(as_set(s,n)) for s in a[2] & b[2])
            actual = a[3] | b[3]
            assert len(actual) <= 2*opt
            pairs += 1
            if n < 3 or rng.randrange(100) == 0:
                assert joint_decide(a[1],b[1]) == bool(a[0] & b[0])
                decisions += 1
    for n in range(4,9):
        for _ in range(30):
            def random_scan():
                return Scan(rng.randrange(3),tuple(Layer(i,tuple((rng.randrange(3),rng.randrange(3))
                    for _ in range(3))) for i in rng.sample(range(n),n)))
            a,b = random_scan(),random_scan()
            truth = any(a.accepts(w) and b.accepts(w) for w in product((0,1), repeat=n))
            assert joint_decide(a,b) == truth
            decisions += 1
    return relations, tested, pairs, decisions


def vertex_cover_number(edges):
    @lru_cache(None)
    def cover(es):
        if not es:
            return 0
        u,v = es[0]
        return 1+min(cover(tuple(e for e in es if x not in e)) for x in (u,v))
    return cover(tuple(edges))


def graph_checks():
    graphs = words = masks = 0
    for n in range(1,6):
        all_edges = list(combinations(range(n),2))
        for mask in range(1 << len(all_edges)):
            edges = [e for i,e in enumerate(all_edges) if mask >> i & 1]
            if any(sum(v in e for e in edges)>3 for v in range(n)):
                continue
            scans, triples = compile_cover(n,edges)
            _, colored = colored_subdivision(n,edges)
            total = len(scans[0].layers)
            assert all(sorted(l.occurrence for l in s.layers)==list(range(total)) for s in scans)
            assert all(s.accepts((1,)*total) for s in scans)
            assert vertex_cover_number([(u,v) for u,v,_ in colored]) == len(edges)+vertex_cover_number(edges)
            checks = product((0,1),repeat=total) if total<=7 else (
                tuple(rng.randrange(2) for _ in range(total)) for _ in range(6))
            for w in checks:
                for color,s in enumerate(scans):
                    assert s.accepts(w) == all(any(w[i] for i in t) for t,e in zip(triples,colored) if e[2]==color)
                words += 1
            if n<=3:
                patterns = range(1 << total) if total<=7 else [rng.randrange(1 << total) for _ in range(24)]
                for s in patterns:
                    fixed = as_set(s,total)
                    assert all(is_strong(scan, fixed) for scan in scans) == all(fixed.intersection(t) for t in triples)
                    masks += 1
            graphs += 1
    return graphs,words,masks


def repeated_block(length):
    # (a OR b OR z0) AND (z0 = z1 = ...). The first two layers remember a OR b.
    acc = ((0,0),(1,2),(2,2))
    first = ((0,0),(0,2),(1,2))
    copies = ((0,0),(1,0),(0,2))
    return Scan(1,(Layer(0,acc),Layer(1,acc),Layer(2,first))+
                tuple(Layer(i,copies) for i in range(3,length+2)))


def clause_product(count):
    layers = []
    for _ in range(count):
        for table in (((0,0),(1,2),(2,2)), ((0,0),(1,2),(2,2)), ((0,0),(0,1),(1,1))):
            layers.append(Layer(len(layers),table))
    return Scan(1,tuple(layers))


if __name__ == "__main__":
    print("relations, masks, ordered pairs, joint decisions:", *test_relations(), flush=True)
    print("graphs, graph words, graph masks:", *graph_checks(), flush=True)
    for length in (1,2,5,17,64):
        scan = repeated_block(length)
        assert not is_strong(scan, set()) and len(minimum_single(scan)) == 1
        assert all(is_strong(scan,{i}) for i in range(length+2))
    for k in (0,1,2,3,7,20):
        scan = clause_product(k)
        assert len(minimum_single(scan)) == k
    print("repeated block lengths 1,2,5,17,64 and clause products 0,1,2,3,7,20 passed")


def rare_checks():
    from scan_fiber_backdoors import rare_slice
    tested = words = 0
    for n in range(5):
        for selectors in (1,2,4):
            for _ in range(14):
                def small():
                    table = lambda: tuple((rng.randrange(3),rng.randrange(3)) for _ in range(3))
                    return Scan(rng.randrange(3),tuple(Layer(i,table()) for i in rng.sample(range(n),n)))
                base = [small(),small()]
                scans = [rare_slice(s,selectors,side) for s,side in zip(base,("left","right"))]
                size = n + selectors + 2
                assert all(sorted(l.occurrence for l in s.layers)==list(range(size)) for s in scans)
                count, distance, originals = [0,0],[0,0],[0,0]
                joint = hits = 0
                for x in product((0,1), repeat=n):
                    core = [s.accepts(x) for s in base]
                    originals = [o+b for o,b in zip(originals,core)]
                    hits += all(core)
                    for guard in product((0,1), repeat=selectors):
                        for tag in product((0,1),repeat=2):
                            w = x+guard+tag
                            answers = [s.accepts(w) for s in scans]
                            joint += all(answers)
                            assert all(answers) == (all(core) and not any(guard) and tag==(0,0))
                            for j,default in enumerate(((0,1),(1,0))):
                                count[j] += answers[j]
                                distance[j] += answers[j] != (tag == default)
                            words += 1
                assert count == [2**(n+selectors)]*2
                assert distance == [2*c for c in originals]
                assert joint == hits
                tested += 1
    return tested,words


if __name__ == "__main__":
    for k in (1,2,5,12):
        a = clause_product(k)
        rotate = lambda i: 3*(i//3) + ((i+1)%3)
        b = Scan(a.start,tuple(Layer(rotate(l.occurrence),l.table) for l in a.layers))
        first,second = minimum_single(a),minimum_single(b)
        assert len(first | second) == 2*k
        assert is_strong(a,first) and is_strong(b,first)
    print("sharp union examples at k=1,2,5,12; rare-slice pairs and full words:", *rare_checks())
