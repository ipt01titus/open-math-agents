"""A single varying physical input bit per vertex and a read-once DAG refinement."""

from collections import defaultdict


def cover_scans(n, edges, allowed):
    """Output explicit width-three A and B row tables; start/sole final 0, dead 2."""
    if len(allowed) != n or any(v not in (0, 1) for v in allowed):
        raise ValueError("one bit per vertex")
    groups = [[] for _ in range(n)]
    a = []
    first_or = ((1, 1, 2), (0, 0, 2))
    last_or = ((0, 2, 2), (0, 0, 2))
    for k, (u, v) in enumerate(edges):
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("loop-free graph required")
        a.extend(((2 * k, first_or), (2 * k + 1, last_or)))
        groups[u].append(2 * k)
        groups[v].append(2 * k + 1)
    b = []
    fields = {}
    for u, ports in enumerate(groups):
        if not ports:
            continue
        dest = 0 if allowed[u] else 2
        fields[u] = (len(b), 1, 0)
        if len(ports) == 1:
            b.append((ports[0], ((0, 2, 2), (dest, 2, 2))))
            continue
        b.append((ports[0], ((1, 2, 2), (dest, 2, 2))))
        b.extend((i, ((2, 1, 2), (0, 2, 2))) for i in ports[1:-1])
        b.append((ports[-1], ((2, 0, 2), (0, 2, 2))))
    return (a, b), fields


def debruijn(k):
    if k < 2:
        raise ValueError("use at least two bits")
    n = 1 << k
    mask = n - 1
    edges = set()
    perms = []
    for flip in range(2):
        perm = [((v << 1) & mask) | ((v >> (k - 1)) ^ flip) for v in range(n)]
        perms.append(perm)
        edges.update((min(u, v), max(u, v)) for u, v in enumerate(perm) if u != v)
    return edges, perms


def two_factors(n, edges):
    """Split a graph of maximum degree four into two path/cycle systems."""
    edges = list(edges)
    degree = [0] * n
    super_edges = []
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError("bad edge")
        degree[u] += 1
        degree[v] += 1
        super_edges.append((u, v))
    if any(d > 4 for d in degree):
        raise ValueError("degree exceeds four")
    super_edges.extend((u + n, v + n) for u, v in edges)
    for u, d in enumerate(degree):
        super_edges.extend([(u, u + n)] * (4 - d))
    adjacency = [[] for _ in range(2 * n)]
    for eid, (u, v) in enumerate(super_edges):
        adjacency[u].append((v, eid))
        adjacency[v].append((u, eid))
    used = set()
    result = [[], []]
    for root in range(2 * n):
        stack = [(root, None)]
        tour = []
        while stack:
            u, arrived = stack[-1]
            while adjacency[u] and adjacency[u][-1][1] in used:
                adjacency[u].pop()
            if adjacency[u]:
                v, eid = adjacency[u].pop()
                used.add(eid)
                stack.append((v, eid))
            else:
                stack.pop()
                if arrived is not None:
                    tour.append(arrived)
        assert len(tour) % 2 == 0
        for parity, eid in enumerate(tour):
            if eid < len(edges):
                result[parity % 2].append(edges[eid])
    return result


def traversals(edges):
    """List (ordered vertices, is_cycle) for nontrivial components."""
    adj = defaultdict(list)
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    if any(len(ns) > 2 for ns in adj.values()):
        raise ValueError("not a path/cycle system")
    used = set()
    out = []
    for start in sorted(adj, key=lambda u: len(adj[u])):
        if start in used:
            continue
        path = [start]
        used.add(start)
        while True:
            nxt = next((v for v in adj[path[-1]] if v not in used), None)
            if nxt is None:
                break
            used.add(nxt)
            path.append(nxt)
        out.append((path, len(adj[start]) == 2))
    return out


class Program:
    """Terminals 0/1; every test's two successors have smaller indices."""

    def __init__(self):
        self.nodes = [None, None]

    def test(self, q, lo, hi):
        if not (0 <= lo < len(self.nodes) and 0 <= hi < len(self.nodes)):
            raise ValueError("successor outside previously built graph")
        self.nodes.append((q, lo, hi))
        return len(self.nodes) - 1

    def trace(self, root, bits):
        reads = []
        while root >= 2:
            q, lo, hi = self.nodes[root]
            reads.append(q)
            root = hi if (bits >> q) & 1 else lo
        return root, reads


def twice_program(factors):
    out = Program()
    root = 1
    for factor in reversed(factors):
        for path, cycle in reversed(traversals(factor)):
            ends = {
                (first, last): root if not cycle or first or last else 0
                for first in (0, 1)
                for last in (0, 1)
            }
            for q in reversed(path[1:]):
                ends = {
                    (first, last): out.test(
                        q, ends[first, 0] if last else 0, ends[first, 1]
                    )
                    for first in (0, 1)
                    for last in (0, 1)
                }
            root = out.test(path[0], ends[0, 0], ends[1, 1])
    return out, root


def boundaries(program, root):
    past = {root: set()}
    for v in range(root, 1, -1):
        if v in past:
            q, lo, hi = program.nodes[v]
            for w in (lo, hi):
                past.setdefault(w, set()).update(past[v] | {q})
    future = {}
    for v in sorted(past):
        if v < 2:
            future[v] = set()
        else:
            q, lo, hi = program.nodes[v]
            future[v] = future[lo] | future[hi] | {q}
    return past, future, {v: past[v] & future[v] for v in past}


def refine(program, root):
    """Compile one copy per assignment to a node's live input coordinates."""
    _, _, live = boundaries(program, root)
    out = Program()
    states = {0: {0: 0}, 1: {0: 1}}

    def edges(w, available):
        retained = live[w] & available
        retained_mask = sum(1 << x for x in retained)
        # Work backwards through a fixed sequence of prefetch queries. Equal
        # retained assignments reach the same subtree, regardless of earlier bits.
        starts = states[w]
        for x in sorted(live[w] - retained, reverse=True):
            bit = 1 << x
            starts = {
                mask: out.test(x, node, starts[mask | bit])
                for mask, node in starts.items()
                if not mask & bit
            }
        return retained_mask, starts

    for v in sorted(live):
        if v < 2:
            continue
        q, lo, hi = program.nodes[v]
        available = live[v] | {q}
        zero_mask, zero_start = edges(lo, available)
        one_mask, one_start = edges(hi, available)
        assignments = [0]
        for x in sorted(live[v]):
            assignments.extend([mask | (1 << x) for mask in assignments])
        copies = {}
        for mask in assignments:
            if q in live[v]:
                if mask & (1 << q):
                    copies[mask] = one_start[mask & one_mask]
                else:
                    copies[mask] = zero_start[mask & zero_mask]
            else:
                copies[mask] = out.test(
                    q,
                    zero_start[mask & zero_mask],
                    one_start[(mask | (1 << q)) & one_mask],
                )
        states[v] = copies
    return out, states[root][0], max(map(len, live.values()), default=0)


def syntactic_read_once(program, root):
    past, _, _ = boundaries(program, root)
    return all(v < 2 or program.nodes[v][0] not in p for v, p in past.items())
