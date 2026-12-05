"""Recognize signed symmetric 3-row blocks and solve their intersection with edge equalities."""

from itertools import combinations, product
import networkx as nx

ALPHABET = (0, 1)
DEAD = 2
TRIPLES = tuple(product(ALPHABET, repeat=3))
FANOUT = frozenset((0, 3))


def block_columns(arity, predicate):
    """Compile each nonempty residual into one of two live states, plus absorbing failure."""
    start = tuple(bool(predicate(w)) for w in product(ALPHABET, repeat=arity))
    current = {start: 0}
    layers = []
    for depth in range(arity):
        following = {}
        columns = [[DEAD] * 3 for _ in ALPHABET]
        for residual, state in current.items():
            half = len(residual) // 2
            for b, tail in enumerate((residual[:half], residual[half:])):
                if not any(tail):
                    continue
                target = (
                    0
                    if depth + 1 == arity
                    else following.setdefault(tail, len(following))
                )
                if target >= 2:
                    raise ValueError("three distinct live suffix functions")
                columns[b][state] = target
        layers.append(tuple(tuple(column) for column in columns))
        current = following
    return layers


def read_block(rows, word):
    state = 0
    for (_, cols), bit in zip(rows, word):
        state = cols[bit][state]
    return state


def recognize(scans):
    """Inputs use states 0/1/2, start and sole accepting state 0, with 2 absorbing."""
    rows, edge_rows = scans
    m = len(rows)
    if len(edge_rows) != m or m % 3 or m % 2:
        raise ValueError("invalid row count")
    for table in scans:
        if sorted(i for i, _ in table) != list(range(m)):
            raise ValueError("not a permutation")
        for _, cols in table:
            if len(cols) != 2 or any(
                len(col) != 3
                or col[DEAD] != DEAD
                or any(q not in (0, 1, 2) for q in col)
                for col in cols
            ):
                raise ValueError("invalid transition table or failure state")
    degrees = []
    owners = {}
    for start in range(0, m, 3):
        triple = rows[start : start + 3]
        outputs = [read_block(triple, w) for w in TRIPLES]
        if 1 in outputs:
            raise ValueError("block may finish in a non-reset live state")
        for signs in TRIPLES:
            weights = [sum(a ^ s for a, s in zip(w, signs)) for w in TRIPLES]
            allowed = frozenset(n for n, q in zip(weights, outputs) if q == 0)
            if all((n in allowed) == (q == 0) for n, q in zip(weights, outputs)):
                for (coord, _), s in zip(triple, signs):
                    owners[coord] = (len(degrees), s)
                degrees.append(allowed)
                break
        else:
            raise ValueError("ternary relation is not signed symmetric")
    pairs = []
    for start in range(0, m, 2):
        chunk = edge_rows[start : start + 2]
        if any(
            read_block(chunk, (a, b)) != (0 if a == b else DEAD)
            for a, b in product(ALPHABET, repeat=2)
        ):
            raise ValueError("pair does not check equality and reset")
        pairs.append(tuple(i for i, _ in chunk))
    return degrees, owners, pairs


def split_edges(degrees, owners, pairs):
    """Use a separate half-edge at each port, even for arcs or parallel edges."""
    lists = list(degrees)
    edges = []
    for left, right in pairs:
        u, s = owners[left]
        v, t = owners[right]
        mid = len(lists)
        # At a middle vertex the two signed incidence values agree or differ.
        lists.append(frozenset((0, 2)) if s == t else frozenset((1,)))
        edges.extend(((u, mid), (v, mid)))
    return lists, edges


def matching_factor(lists, edges):
    if any(not choices for choices in lists):
        return None
    terminals = [[] for _ in lists]
    graph = nx.Graph()
    links = []
    for eid, (u, v) in enumerate(edges):
        left = ("port", eid, 0)
        right = ("port", eid, 1)
        links.append((left, right))
        terminals[u].append(left)
        terminals[v].append(right)
        graph.add_edge(left, right)
    global_pool = []
    total_slots = 0
    for v, choices in enumerate(lists):
        low, high = min(choices), max(choices)
        slots = [("slot", v, k) for k in range(high)]
        graph.add_nodes_from(slots)
        graph.add_edges_from(product(terminals[v], slots))
        optional = slots[low:]
        total_slots += high
        if choices == frozenset(range(low, high + 1)):
            global_pool.extend(optional)
        elif choices == frozenset(range(low, high + 1, 2)):
            graph.add_edges_from(combinations(optional, 2))
        else:
            raise ValueError("degree set is neither an interval nor a parity interval")
    if total_slots % 2:
        global_pool.append(("balance",))
    graph.add_nodes_from(global_pool)
    graph.add_edges_from(combinations(global_pool, 2))
    matching = nx.max_weight_matching(graph, maxcardinality=True)
    if len(matching) * 2 != len(graph):
        return None
    partner = {a: b for x, y in matching for a, b in ((x, y), (y, x))}
    return [int(partner[a] != b) for a, b in links]


def equal_components(degrees, owners, pairs):
    """For each connected set of equal triples, compute offsets from one root bit."""
    adjacency = {v: [] for v, d in enumerate(degrees) if d == FANOUT}
    for a, b in pairs:
        u, s = owners[a]
        v, t = owners[b]
        if u in adjacency and v in adjacency:
            adjacency[u].append((v, s ^ t))
            adjacency[v].append((u, s ^ t))
    seen = set()
    components = []
    for root in adjacency:
        if root in seen:
            continue
        offsets = {root: 0}
        queue = [root]
        for u in queue:
            for v, delta in adjacency[u]:
                expected = offsets[u] ^ delta
                if v not in offsets:
                    offsets[v] = expected
                    queue.append(v)
                elif offsets[v] != expected:
                    return None
        seen.update(offsets)
        components.append(offsets)
    return components


def solve(scans):
    """Return a common accepted word or None, using at most 2^c blossom calls."""
    degrees, owners, pairs = recognize(scans)
    components = equal_components(degrees, owners, pairs)
    if components is None:
        return None
    lists, edges = split_edges(degrees, owners, pairs)
    for choices in product(ALPHABET, repeat=len(components)):
        for orientation, offsets in zip(choices, components):
            for v, offset in offsets.items():
                lists[v] = frozenset((3 * (orientation ^ offset),))
        factor = matching_factor(lists, edges)
        if factor is not None:
            word = [0] * (2 * len(pairs))
            for e, (left, right) in enumerate(pairs):
                word[left] = factor[2 * e] ^ owners[left][1]
                word[right] = factor[2 * e + 1] ^ owners[right][1]
            return tuple(word)
    return None


def make_scans(rules, pairs):
    rows = []
    for v, (degrees, signs) in enumerate(rules):
        cols = block_columns(
            3, lambda w: sum(x ^ s for x, s in zip(w, signs)) in degrees
        )
        rows.extend(zip(range(3 * v, 3 * v + 3), cols))
    eq = block_columns(2, lambda w: w[0] == w[1])
    edge_rows = [row for a, b in pairs for row in zip((a, b), eq)]
    return rows, edge_rows


def encode_cnf(clauses):
    """Fixed-parameter reduction: auxiliary chain variables never need an equal triple."""
    clauses = [tuple(c) for c in clauses]
    if any(not x for c in clauses for x in c):
        raise ValueError("variable indices must be nonzero")
    if any(not c for c in clauses):
        return make_scans(
            [(frozenset(), (0, 0, 0)), (frozenset(range(4)), (0, 0, 0))],
            [(0, 3), (1, 4), (2, 5)],
        )
    original = {abs(x) for clause in clauses for x in clause}
    fresh = max(original, default=0) + 1
    triples = []
    # Triplication lets every original variable be wired by a simple cycle.
    for clause in clauses * 3:
        if len(clause) <= 3:
            triples.append(clause + (clause[-1],) * (3 - len(clause)))
            continue
        tail_var = fresh
        fresh += 1
        triples.append((clause[0], clause[1], tail_var))
        for x in clause[2:-2]:
            triples.append((-tail_var, x, fresh))
            tail_var = fresh
            fresh += 1
        triples.append((-tail_var, clause[-2], clause[-1]))
    rules = []
    occurrences = {}
    pairs = []
    for c, literals in enumerate(triples):
        rules.append((frozenset((1, 2, 3)), tuple(int(x < 0) for x in literals)))
        for j, x in enumerate(literals):
            occurrences.setdefault(abs(x), []).append(3 * c + j)
    for x, ports in occurrences.items():
        if x not in original:
            assert len(ports) == 2
            pairs.append(tuple(ports))
            continue
        assert len(ports) >= 3
        cycle = []
        for port in ports:
            base = 3 * len(rules)
            rules.append((FANOUT, (0, 0, 0)))
            pairs.append((port, base))
            cycle.append(base)
        for i, base in enumerate(cycle):
            pairs.append((base + 1, cycle[(i + 1) % len(cycle)] + 2))
    return make_scans(rules, pairs)
