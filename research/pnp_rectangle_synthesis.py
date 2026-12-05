"""Exhaustive deficiency-2 encoding search for (a AND b) OR (c AND d).

Usage: python3 research/pnp_rectangle_synthesis.py
The default checks zero to two auxiliary Boolean variables. No SAT package
is used. The output reports a counterexample encoding immediately if found.
"""
from functools import lru_cache
from itertools import product


def find_encoding(aux):
    names = 4 + aux
    copies = 1 << aux
    positive = [x for x in range(16) if x & 3 == 3 or x & 12 == 12]
    negative = [x for x in range(16) if x not in positive]
    bad_count = len(negative)*copies
    total_bad = (1 << bad_count)-1
    max_rows = 2+aux
    # -1 means absent, 0/1 is the variable value that falsifies this literal.
    patterns = list(product((-1,0,1), repeat=names))
    index = {p:i for i,p in enumerate(patterns)}
    clauses = []
    for pattern in patterns:
        specified = sum(1 << v for v,b in enumerate(pattern) if b >= 0)
        bits = sum(1 << v for v,b in enumerate(pattern) if b == 1)
        def excluded(words):
            mask = 0
            for i,x in enumerate(words):
                for z in range(copies):
                    if ((x | (z << 4)) & specified) == bits:
                        mask |= 1 << (i*copies + z)
            return mask
        parents = [index[pattern[:v]+(-1,)+pattern[v+1:]]
                   for v in range(4) if pattern[v] != -1]
        clauses.append((excluded(positive), excluded(negative), specified >> 4, parents))

    @lru_cache(None)
    def within_deficit(supports):
        # Hall on every row subset, restricting neighbors to auxiliary variables.
        for subset in range(1 << len(supports)):
            neighbors = 0
            for i,s in enumerate(supports):
                if subset >> i & 1:
                    neighbors |= s
            if bin(subset).count('1') > 2 + bin(neighbors).count('1'):
                return False
        return True

    examined = 0
    for tail in product(range(copies), repeat=len(positive)-1):
        # Bit complementation fixes the first witness to zero without loss.
        witness = (0,) + tail
        examined += 1
        keep = sum(1 << (i*copies + z) for i,z in enumerate(witness))
        eligible = [not (blocked & keep) for blocked,_,_,_ in clauses]
        candidates = [i for i,(_,covered,_,parents) in enumerate(clauses)
                      if covered and eligible[i] and not any(eligible[j] for j in parents)]
        hits = [[] for _ in range(bad_count)]
        for i in candidates:
            rest = clauses[i][1]
            while rest:
                bit = rest & -rest
                hits[bit.bit_length()-1].append(i)
                rest ^= bit
        bit_order = sorted(range(bad_count), key=lambda b:len(hits[b]))
        failed = set()

        def search(uncovered, supports):
            if not uncovered:
                return ()
            if len(supports) == max_rows:
                return None
            key = uncovered, supports
            if key in failed:
                return None
            b = next(b for b in bit_order if uncovered >> b & 1)
            for i in hits[b]:
                _, covered, support, _ = clauses[i]
                remaining = uncovered & ~covered
                if remaining and len(supports)+1 == max_rows:
                    continue
                new = tuple(sorted(supports+(support,)))
                if not within_deficit(new):
                    continue
                solution = search(remaining, new)
                if solution is not None:
                    return (i,)+solution
            failed.add(key)
            return None

        solution = search(total_bad, ())
        if solution is not None:
            rows = tuple(patterns[i] for i in solution)
            # Directly verify every visible assignment by exhaustive projection.
            def passes(p, word):
                return any(b >= 0 and b != (word >> v & 1) for v,b in enumerate(p))
            verified = {x for x in range(16) if any(
                all(passes(p,x | (z << 4)) for p in rows) for z in range(copies))}
            assert verified == set(positive)
            return examined, rows
    return examined, None


if __name__ == '__main__':
    for bound in range(3):
        count, result = find_encoding(bound)
        print('auxiliaries',bound,'witness maps',count,'encoding',result,flush=True)
