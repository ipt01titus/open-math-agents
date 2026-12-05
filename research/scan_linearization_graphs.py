"""Explicit reset scan inputs for graph products and perfect matchings."""

from scan_symmetric_matching import encode_cnf, make_scans


def check_graph(n, edges):
    if (
        n < 0
        or len(set(edges)) != len(edges)
        or any(not 0 <= i < j < n for i, j in edges)
    ):
        raise ValueError("use distinct pairs 0 <= i < j < n")


def graph_products(n, edges):
    """Return scans and the variable whose bit is copied at each word coordinate."""
    edges = list(edges)
    check_graph(n, edges)
    clauses = []
    used = set()
    for k, (i, j) in enumerate(edges):
        z, u, v = n + k + 1, i + 1, j + 1
        used.update((i, j))
        clauses.extend(((-z, u), (-z, v), (z, -u, -v)))
    clauses.extend((i + 1, -(i + 1)) for i in range(n) if i not in used)
    scans = encode_cnf(clauses)
    occurrence = []
    for clause in clauses * 3:
        occurrence.extend(
            abs(x) - 1 for x in clause + (clause[-1],) * (3 - len(clause))
        )
    # The encoder appends an equality triple at each occurrence, in the order
    # variables were first encountered. Its three ports all carry this variable.
    blocks = {}
    for variable in occurrence:
        blocks[variable] = blocks.get(variable, 0) + 1
    owners = occurrence + [v for v, count in blocks.items() for _ in range(3 * count)]
    return scans, owners


def matching_scans(n, edges):
    """Graph has even order and positive minimum degree. Return rows and an affine lift.

    Each word coordinate is constant + sum(coeff[e] * x[e]) over the reals.
    Here all nonconstant coefficient lists have a common sign.
    """
    edges = list(edges)
    check_graph(n, edges)
    incidences = [[] for _ in range(n)]
    for eid, (i, j) in enumerate(edges):
        incidences[i].append(eid)
        incidences[j].append(eid)
    if n % 2 or any(not row for row in incidences):
        raise ValueError("requires even order and positive degrees")
    rules = []
    pairs = []
    linear = []
    edge_ports = [[] for _ in edges]
    spare = []
    for incident in incidences:
        first = 3 * len(rules)
        for j, eid in enumerate(incident):
            base = 3 * len(rules)
            rules.append(({1}, (int(j > 0), 0, 0)))
            if j:
                pairs.append((base - 1, base))
            edge_ports[eid].append(base + 1)
            incoming = (1, -1, tuple(incident[:j])) if j else (0, 0, ())
            linear.extend((incoming, (0, 1, (eid,)), (1, -1, tuple(incident[: j + 1]))))
        pin = 3 * len(rules)
        rules.append(({0}, (0, 0, 0)))
        linear.extend([(0, 0, ())] * 3)
        pairs.extend(((first, pin), (pin - 1, pin + 1)))
        spare.append(pin + 2)
    pairs.extend(zip(spare[::2], spare[1::2]))
    pairs.extend(tuple(p) for p in edge_ports)
    return make_scans(rules, pairs), linear


def lift_matching(linear, point):
    return tuple(c + sign * sum(point[e] for e in ids) for c, sign, ids in linear)


def reads(scans, word):
    for table in scans:
        s = 0
        for i, cols in table:
            s = cols[word[i]][s]
        if s != 0:
            return False
    return True


def pin_product_inputs(scans, owners, parameters):
    """Specify each orientation in one comparison block of scanner B.

    Each chosen block reads (b,c) and accepts exactly b=c=p for its own
    parameter bit p. All row coordinates and all other transition tables
    are fixed. Every physical input bit therefore depends on at most one p.
    """
    from scan_symmetric_matching import block_columns

    if set(owners) != set(range(len(parameters))) or any(
        b not in (0, 1) for b in parameters
    ):
        raise ValueError("one bit per orientation required")
    B = list(scans[1])
    seen = set()
    for pos in range(0, len(B), 2):
        i, j = B[pos][0], B[pos + 1][0]
        v = owners[i]
        if v != owners[j]:
            raise ValueError("pair links different orientations")
        if v not in seen:
            p = parameters[v]
            cols = block_columns(2, lambda w: w[0] == w[1] == p)
            B[pos], B[pos + 1] = (i, cols[0]), (j, cols[1])
            seen.add(v)
    return scans[0], B
