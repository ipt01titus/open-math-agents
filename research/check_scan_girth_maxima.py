"""Small exhaustive formula and boundary checks, plus reconstruction after independent shuffles."""
from collections import Counter
from itertools import combinations, product
from random import Random
from scan_cubic_quotient import CAP, UNIQUE, covers, kernel_dimension, scanners, word
from scan_girth_maxima import (components,cubic_extension,cubicize,exact_one,formula_extension,
                               formula_rows,incidence,lift,lift_extension,matching_rows,octagons,peel)
from scan_permutation_text import serialized
from scan_witness_budget import accepted

EXAMPLE = ((6,0,7),(5,3,4),(2,7,8),(6,1,4),(7,3,2),(1,5,6),(8,0,1),(8,2,5),(0,4,3))


def formula_checks():
    count = 0
    for clause in product((-2,-1,1,2),repeat=3):
        for bits in range(4):
            formula = (clause,)
            rows = formula_rows(2,formula)
            assignment = {1-(bits&1),3-((bits>>1)&1),5}
            local_count = sum(exact_one(rows,assignment|{6+i for i in range(6) if aux>>i&1})
                              for aux in range(64))
            hits = sum(bool(bits >> (abs(lit)-1)&1)==(lit>0) for lit in clause)
            assert local_count==hits
            chosen = formula_extension(2,formula,bits)
            assert (chosen is not None)==bool(hits)
            if chosen is not None:
                cubic,labels = cubicize(rows)
                assert len(cubic)==21*len(rows) and exact_one(rows,chosen)
                assert exact_one(cubic,cubic_extension(cubic,labels,chosen))
            count += 1
    return count


def guard_checks():
    rows = matching_rows()
    punct = incidence(rows)
    adj = [vs-{0} for vs in punct]
    adj[0] = set()
    cycles = list(octagons(adj))
    edges = {tuple(sorted((a,b))) for c in cycles for a,b in zip(c,c[1:]+c[:1])}
    assert (len(cycles),len(edges))==(66,42)
    original = incidence(rows)
    for a,b in combinations(range(30),2):
        assert len(components(original,set(range(30))-{a,b}))==1
    for start in range(30):
        seen,layer = {start},{start}
        for level in range(3):
            nxt = set().union(*(original[v] for v in layer))-seen
            assert len(nxt)==3*(2**level)
            seen.update(nxt)
            layer = nxt
    exact = Counter()
    parity = Counter()
    for mask in range(1<<14):
        values = [sum(mask>>(v-1)&1 for v in row if v) for row in rows]
        for ports in range(8):
            counts = [values[i]+(ports>>i&1) for i in range(3)] + values[3:]
            if all(c==1 for c in counts):
                exact[ports] += 1
            if all(c%2==0 for c in counts):
                parity[ports] += 1
    assert exact=={0:4,7:2} and parity=={0:16,7:16}
    return exact,parity


def shuffle_rows(rows,rng):
    perm = list(range(len(rows)))
    rng.shuffle(perm)
    out = [[perm[v] for v in row] for row in rows]
    for row in out:
        rng.shuffle(row)
    rng.shuffle(out)
    return tuple(tuple(row) for row in out)


def lift_checks():
    rng = Random(1781858)
    examples = [CAP,UNIQUE,EXAMPLE,((0,0,0),),((0,0,1),(1,1,0))]
    for _ in range(12):
        slots = list(range(6))*3
        rng.shuffle(slots)
        examples.append(tuple(tuple(slots[i:i+3]) for i in range(0,18,3)))
    total = 0
    for core in examples:
        original = list(covers(core))
        big = lift(core)
        assert len(big)==93*len(core)
        assert kernel_dimension(big)==kernel_dimension(core)+24*len(core)
        for selected in original:
            assert exact_one(big,lift_extension(len(core),selected))
        hidden = shuffle_rows(big,rng)
        small,extend = peel(hidden)
        found = list(covers(small))
        assert len(found)==len(original)
        for chosen in found:
            assert exact_one(hidden,extend(chosen))
        total += 1
    big = lift(EXAMPLE)
    chosen = lift_extension(9,{3,6,8})
    assert accepted(scanners(big),word(big,chosen))
    print("Nine-row lift: clauses, parity nullity, encoded bits, 8-cycles:",
          len(big),kernel_dimension(big),len(serialized(scanners(big))),sum(1 for _ in octagons(incidence(big))))
    for core in (((0,0,0),), ((0,1,2),)*3):
        two = shuffle_rows(lift(shuffle_rows(lift(core),rng)),rng)
        one,outer = peel(two)
        base,inner = peel(one)
        choices = list(covers(base))
        assert len(choices)==len(list(covers(core))) and len(base)==len(core)
        assert all(exact_one(two,outer(inner(z))) for z in choices)
    tiny = incidence(lift(((0,0,0),)))
    nodes = set(range(len(tiny)))
    for a,b in combinations(nodes,2):
        assert len(components(tiny,nodes-{a,b}))==1
    return total


if __name__=="__main__":
    print("Clause/assignment checks:",formula_checks(),flush=True)
    print("Exact and parity fibers on all 131072 patch assignments:",guard_checks(),flush=True)
    print("Independently relabeled lifts:",lift_checks(),flush=True)
