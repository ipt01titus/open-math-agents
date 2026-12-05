"""Reproduce the rectangle and exact-one experiments with Python 3.9+.

Literal IDs are 2*v for the negative literal, 2*v+1 for the positive.
A clause is a tuple of literal IDs. Empty and repeated rows are allowed.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


def truth(word, lit):
    return ((word >> (lit // 2)) & 1) == (lit & 1)


def models(rows, word):
    return all(any(truth(word, l) for l in row) for row in rows)


def max_deficit(rows):
    # Maximum bipartite matching by iterative augmenting paths.
    matched_row = {}
    matched_var = {}
    for start in range(len(rows)):
        trail = {start: None}
        pending = [start]
        found = None
        while pending and found is None:
            i = pending.pop()
            for l in rows[i]:
                v = l // 2
                if v not in matched_var:
                    found = (i, v)
                    break
                j = matched_var[v]
                if j not in trail:
                    trail[j] = i
                    pending.append(j)
        if found is not None:
            i, v = found
            while i is not None:
                old = matched_row.get(i)
                matched_row[i] = v
                matched_var[v] = i
                i, v = trail[i], old
    return len(rows) - len(matched_row)


def rectangle_encoding(n, literals, cut):
    ports = len(literals)
    base = n * ports
    rows = []
    for layer in range(ports):
        for v in range(n):
            next_var = ((layer + 1) % ports) * n + v
            rows.append((2 * (layer*n + v), 2 * next_var + 1))
    for i, lit in enumerate(literals):
        rows.append((2*i*n + lit, 2*(base+i) + int(i < cut)))
    for i in range(ports-1):
        rows.append((2*(base+i), 2*(base+i+1) + 1))
    return rows, base


def check_rectangles():
    encodings = words = witnesses = inconsistent = 0
    n = 2
    for ports in range(2, 5):
        for cut in range(1, ports):
            for literals in product(range(2*n), repeat=ports):
                cnf, base = rectangle_encoding(n, literals, cut)
                assert max_deficit(cnf) == ports-1
                source = list(product(literals[:cut], literals[cut:]))
                encodings += 1
                for a in range(1 << n):
                    copies = sum(a << (n*i) for i in range(ports))
                    accepted = models(source, a)
                    vals = [flags for flags in range(1 << ports)
                            if models(cnf, copies | (flags << base))]
                    assert bool(vals) == accepted
                    words += 1
                    for b in (0, 1):
                        if not models(cnf, copies | (((1 << ports)-1)*b << base)):
                            continue
                        w = copies | (((1 << ports)-1)*b << base)
                        chosen = []
                        for i, row in enumerate(cnf):
                            hit = [l for l in row if truth(w, l)]
                            if base <= i < base+ports and truth(w, row[1]):
                                chosen.append(row[1])
                            else:
                                chosen.append(hit[0])
                        load = Counter(l//2 for l in chosen)
                        assert len(load) == base+ports
                        assert max(load.values()) <= 2
                        assert sum(v == 2 for v in load.values()) == ports-1
                        witnesses += 1
                    # A common assignment with all pairs true may give both uniform witnesses.
                if ports == 2:
                    for assignment in range(1 << (base+ports)):
                        if models(cnf, assignment):
                            first = assignment & ((1 << n)-1)
                            assert all((assignment >> (layer*n)) & ((1 << n)-1) == first
                                       for layer in range(ports))
                            assert models(source, first)
                        inconsistent += 1
    # Factoring without the complete rectangle incorrectly rules out the word
    # whose sole false cross-pair is precisely the omitted one.
    pairs = [(1,5),(1,7),(3,5),(3,7)]
    assert models(pairs[:-1], 0b0101) and not models(pairs, 0b0101)
    # A naive single flag would have to witness all ten right clauses at this word.
    lits = tuple(2*i+1 for i in range(20))
    cnf, _ = rectangle_encoding(20,lits,10)
    assert max_deficit(cnf) == 19
    assert 10 == sum(not truth((1<<10)-1,l) for l in lits[10:])
    return encodings, words, witnesses, inconsistent


def two_sat(n, rows):
    """Solve binary clauses (unit clauses repeat their literal), returning a bit word or None."""
    adj = [[] for _ in range(2*n)]
    rev = [[] for _ in range(2*n)]
    for u, v in rows:
        for i, j in ((u ^ 1, v), (v ^ 1, u)):
            adj[i].append(j)
            rev[j].append(i)
    order = []
    seen = set()
    for start in range(2*n):
        if start in seen:
            continue
        stack = [(start, False)]
        while stack:
            i, leaving = stack.pop()
            if leaving:
                order.append(i)
            elif i not in seen:
                seen.add(i)
                stack.append((i,True))
                stack.extend((j,False) for j in adj[i] if j not in seen)
    component = [-1] * (2*n)
    for count, start in enumerate(reversed(order)):
        if component[start] != -1:
            continue
        component[start] = count
        stack = [start]
        while stack:
            for j in rev[stack.pop()]:
                if component[j] == -1:
                    component[j] = count
                    stack.append(j)
    if any(component[2*i] == component[2*i+1] for i in range(n)):
        return None
    return sum(int(component[2*i+1] > component[2*i]) << i for i in range(n))


def exact_one_solver(n, triples):
    """Project one globally private coordinate per eligible triple and decode a model."""
    frequency = Counter(l//2 for row in triples for l in row)
    binary, private, core = [], [], []
    for row in triples:
        pick = next((i for i,l in enumerate(row) if frequency[l//2] == 1), None)
        if pick is None:
            core.append(row)
            binary.extend((u ^ 1, v ^ 1) for u, v in combinations(row, 2))
        else:
            p = row[pick]
            u, v = (l for i, l in enumerate(row) if i != pick)
            binary.append((u ^ 1, v ^ 1))
            private.append((u,v,p))
    for choice in product(*core):
        a = two_sat(n, binary + [(l,l) for l in choice])
        if a is None:
            continue
        for u, v, p in private:
            literal_needed = not (truth(a,u) or truth(a,v))
            bit = p & 1 if literal_needed else (p & 1) ^ 1
            a = (a & ~(1 << (p//2))) | (bit << (p//2))
        return a
    return None


def exactly(rows, a):
    return all(sum(truth(a,l) for l in row) == 1 for row in rows)


def check_private():
    n = 4
    triples = [tuple(2*v+b for v,b in zip(s,signs))
               for s in combinations(range(n),3) for signs in product(range(2),repeat=3)]
    yes = no = private_rows = 0
    for h in range(5):
        for formula in combinations(triples, h):
            a = exact_one_solver(n, formula)
            valid = [w for w in range(1 << n) if exactly(formula,w)]
            assert (a is None) == (not valid)
            if a is None:
                no += 1
            else:
                assert a in valid
                yes += 1
            frequency = Counter(l//2 for row in formula for l in row)
            private_rows += sum(any(frequency[l//2] == 1 for l in row) for row in formula)
    # All four binary clauses on two bits occur through private signed triples.
    # This h=0 formula is unsatisfiable, so decoding must also handle negative cases.
    unsat = [(u, v, 2*(2+i)+1) for i,(u,v) in enumerate(product((0,1),(2,3)))]
    assert exact_one_solver(6,unsat) is None
    # Repeated variables or opposite signs within a triple are counted by positions.
    for row in product(range(4), repeat=3):
        a = exact_one_solver(2,[row])
        assert (a is not None) == any(exactly([row],w) for w in range(4))
        assert a is None or exactly([row],a)
    return yes, no, private_rows


def check_joint_rewrites():
    # Two original bits, two copies of each. Variables 0,1 are the first
    # pair of copies, 2,3 the second pair. Variable 4 is existential.
    guards = [(0,3),(2,1),(4,7),(6,5)]
    rows = [tuple(2*v+int(d == 2) for v,d in zip((0,2,4),ds) if d)
            for ds in product(range(3),repeat=3)]
    identities = certs = 0
    for size in range(4):
        for chosen in combinations(rows,size):
            aux_parts = [tuple(l for l in row if l//2 == 4) for row in chosen]
            expected = max_deficit(aux_parts)
            assert max_deficit(guards + list(chosen)) == expected
            identities += 1
            accepted = set()
            for a in range(4):
                copies = (3 if a & 1 else 0) | (12 if a & 2 else 0)
                if any(models(chosen,copies | flag) for flag in (0,16)):
                    accepted.add(a)
            for a in accepted:
                cost = min(bin(mask).count('1') for mask in range(4)
                           if all(b in accepted for b in range(4) if (a ^ b) & mask == 0))
                assert cost <= expected
                certs += 1
    return identities, certs


def check_incompatibilities():
    # Exhaust every non-tautological clause on three visible and one auxiliary
    # bits, all subsets of at most three rows, and all eight choices of pins.
    clauses = [tuple(2*v+int(d == 2) for v,d in enumerate(ds) if d)
               for ds in product(range(3),repeat=4)]
    tables = [sum(1 << w for w in range(16) if models((row,),w)) for row in clauses]

    @lru_cache(None)
    def connected_pin_choices(accepted):
        valid = [a for a in range(8) if accepted >> a & 1]
        hits = 0
        for pol in range(8):
            possible = [{a for a in valid if not ((pol ^ a) >> i & 1)} for i in range(3)]
            if not all(possible):
                continue
            edges = sum(possible[i].isdisjoint(possible[j]) for i,j in combinations(range(3),2))
            if edges >= 2:
                hits += 1
        return hits

    formulas = implications = 0
    for m in range(4):
        for chosen in combinations(range(len(clauses)), m):
            table = 65535
            for i in chosen:
                table &= tables[i]
            hits = connected_pin_choices((table | (table >> 8)) & 255)
            if hits:
                aux = [tuple(l for l in clauses[i] if l//2 == 3) for i in chosen]
                assert max_deficit(aux) >= 2
            formulas += 1
            implications += hits
    return formulas, implications


def check_networks():
    edges = list(permutations(range(3), 2))
    examined = faithful = 0
    for edge_bits in range(1 << len(edges)):
        wires = [e for i,e in enumerate(edges) if edge_bits >> i & 1]
        reach = [{v} for v in range(3)]
        for u,v in wires:
            reach[u].add(v)
        for k in range(3):
            for u in range(3):
                if k in reach[u]:
                    reach[u] |= reach[k]
        link_clauses = [(2*u, 2*v+1) for u,v in wires]
        admissible = [s for s in range(8) if models(link_clauses,s)]
        for pins in product(range(3),repeat=4):
            every_path = all(r in reach[l] for l in pins[:2] for r in pins[2:])
            # Each mask collects the visible ports a given allowed flag word
            # permits to be false. Visible true literals impose no flag constraint.
            allowed = [sum(1 << i for i,v in enumerate(pins)
                           if ((s >> v) & 1) == (i < 2)) for s in admissible]
            projected = {a for a in range(16) if any((15 ^ a) & ~mask == 0 for mask in allowed)}
            target = {a for a in range(16) if a & 3 == 3 or a >> 2 == 3}
            assert target <= projected
            assert (projected == target) == every_path
            if every_path:
                aux = [(2*v+int(i < 2),) for i,v in enumerate(pins)] + link_clauses
                assert max_deficit(aux) >= 3
                faithful += 1
            examined += 1
    return examined, faithful


if __name__ == '__main__':
    print('rectangle encodings, source words, unit witnesses, full assignment checks:',check_rectangles(),flush=True)
    print('joint rewrite identities, accepting-word certificate bounds:',check_joint_rewrites(),flush=True)
    print('general CNF encodings, connected pin choices:',check_incompatibilities(),flush=True)
    print('networks checked, faithful networks:',check_networks(),flush=True)
    print('exact-one SAT, UNSAT, private rows across exhaustive corpus:',check_private(),flush=True)
