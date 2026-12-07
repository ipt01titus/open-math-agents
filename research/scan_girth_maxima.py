"""Linear 3-SAT to cubic positive exact-one, and a girth-eight lift."""
from collections import Counter
from itertools import combinations

from scan_cubic_quotient import validate


def exact_one(rows, selected):
    return all(sum(v in selected for v in row) == 1 for row in rows)


def formula_rows(n, clauses):
    """Variable pairs (2*i,2*i+1) encode a bit and its negation."""
    if n <= 0 or any(len(row) != 3 or any(not 1 <= abs(lit) <= n for lit in row)
                     for row in clauses):
        raise ValueError("expected three literal positions and positive variable count")
    zero, one = 2*n, 2*n+1
    rows = [(zero,zero,one)] + [(2*i,2*i+1,zero) for i in range(n)]
    for j,clause in enumerate(clauses):
        a = one+1+6*j
        rows.append((a,a+1,a+2))
        for i,lit in enumerate(clause):
            opposite = 2*(abs(lit)-1) + int(lit>0)
            rows.append((a+i,opposite,a+3+i))
    return tuple(rows)


def formula_extension(n, clauses, bits):
    selected = {2*n+1} | {2*i + int(not (bits >> i & 1)) for i in range(n)}
    for j,clause in enumerate(clauses):
        hits = [bool(bits >> (abs(lit)-1) & 1) == (lit>0) for lit in clause]
        if not any(hits):
            return None
        a = 2*n+2+6*j
        first = hits.index(True)
        selected.add(a+first)
        selected.update(a+3+i for i in range(3) if hits[i] and i != first)
    return selected


def hub_edges(e):
    """Connected cubic multigraph on 2e hubs with 3e distinct edge slots."""
    return [(i,(i+1)%(2*e)) for i in range(2*e)] + [(i,i+e) for i in range(e)]


def cubicize(rows):
    """Return cubic rows and the old variable label carried by each edge terminal."""
    labels = [v for row in rows for _ in range(3) for v in row]
    positions = {}
    for i,v in enumerate(labels):
        positions.setdefault(v,[]).append(i)
    out = [tuple(range(i,i+3)) for i in range(0,len(labels),3)]
    next_var = len(labels)
    for v in sorted(positions):
        ports = positions[v]
        e = len(ports)//3
        hubs = [[] for _ in range(2*e)]
        for port,(a,b) in zip(ports,hub_edges(e)):
            hubs[a].append(port)
            hubs[b].append(port)
        for hub in hubs:
            out.extend((next_var,next_var+1,port) for port in hub)
            next_var += 2
    validate(out)
    return tuple(out), tuple(labels)


def cubic_extension(cubic, labels, source):
    chosen = {i for i,v in enumerate(labels) if v in source}
    for a,_,t in cubic[len(labels)//3::3]:
        if t not in chosen:
            chosen.add(a)
    return chosen


def matching_rows():
    """15 variables are pairs of six points; 15 rows are their perfect matchings."""
    pairs = tuple(combinations(range(6),2))
    return tuple(ids for ids in combinations(range(15),3)
                 if len({v for i in ids for v in pairs[i]}) == 6)


def lift(rows):
    """Expand each variable into 9 terminals and six punctured matching graphs."""
    validate(rows)
    guard = matching_rows()
    r = len(rows)
    out, seen = [], [0]*r
    for row in rows:
        lanes = [[],[],[]]
        for v in row:
            slot = seen[v]
            seen[v] += 1
            for j,lane in enumerate(lanes):
                lane.append(9*v+3*slot+j)
        out.extend(tuple(lane) for lane in lanes)
    for v in range(r):
        hubs = [[3*i+j for j in range(3)] for i in range(3)]
        hubs.extend([[3*i+j for i in range(3)] for j in range(3)])
        for h,ports in enumerate(hubs):
            offset = 9*r+14*(6*v+h)
            replacements = iter(9*v+e for e in ports)
            for row in guard:
                out.append(tuple(offset+i-1 if i else next(replacements) for i in row))
    validate(out)
    return tuple(out)


def lift_extension(r, source):
    pairs = tuple(combinations(range(6),2))
    chosen = {9*v+i for v in source for i in range(9)}
    for v in range(r):
        star = 0 if v in source else 2
        for h in range(6):
            offset = 9*r+14*(6*v+h)
            chosen.update(offset+i-1 for i,pair in enumerate(pairs) if i and star in pair)
    return chosen


def incidence(rows):
    r = len(rows)
    adj = [set() for _ in range(2*r)]
    for j,row in enumerate(rows,r):
        for v in row:
            adj[v].add(j)
            adj[j].add(v)
    return adj


def octagons(adj):
    """List each simple 8-cycle once, from its least vertex in the smaller direction."""
    def extend(path):
        start = path[0]
        if len(path) == 8:
            if start in adj[path[-1]] and path[1] < path[-1]:
                yield tuple(path)
            return
        for v in adj[path[-1]]:
            if v > start and v not in path:
                yield from extend(path+[v])
    for start in range(len(adj)):
        yield from extend([start])


def components(adj, vertices):
    remaining = set(vertices)
    result = []
    while remaining:
        first = remaining.pop()
        part, stack = {first}, [first]
        while stack:
            v = stack.pop()
            new = remaining.intersection(adj[v])
            remaining.difference_update(new)
            part.update(new)
            stack.extend(new)
        result.append(part)
    return result


def local_completion(rows, inner, bit):
    """Search only the 14 internal variables, with each boundary bit prescribed."""
    masks = {v:0 for v in inner}
    used = 0
    for i,row in enumerate(rows):
        for v in row:
            if v in inner:
                masks[v] |= 1 << i
            elif bit:
                if used >> i & 1:
                    return None
                used |= 1 << i
    full = (1 << len(rows))-1

    def solve(done):
        if done == full:
            return ()
        todo = full ^ done
        first = (todo & -todo).bit_length()-1
        for v in rows[first]:
            if v in masks and not (masks[v] & done):
                rest = solve(done | masks[v])
                if rest is not None:
                    return (v,)+rest
        return None
    return solve(used)


def peel(rows):
    """Recover the reduced formula and witness decoder independent of vertex and port labels."""
    validate(rows)
    r = len(rows)
    adj = incidence(rows)
    if any(len(a)!=3 for a in adj):
        raise ValueError("simple graph required")
    marked = [set() for _ in adj]
    for cycle in octagons(adj):
        for a,b in zip(cycle,cycle[1:]+cycle[:1]):
            marked[a].add(b)
            marked[b].add(a)
    patches = components(marked,(i for i,nb in enumerate(marked) if nb))
    if not patches:
        raise ValueError("no matching patches")
    outside = set(range(r))
    external = set(range(r,2*r))
    details = []
    terminal_graph = [set() for _ in range(r)]
    for part in patches:
        variables = {v for v in part if v<r}
        clauses = part-variables
        if len(variables)!=14 or len(clauses)!=15 or any(adj[v]-clauses for v in variables):
            raise ValueError("invalid patch shape")
        ports = [v for j in clauses for v in adj[j]-variables]
        if len(ports)!=3 or len(set(ports))!=3:
            raise ValueError("invalid patch boundary")
        patch_rows = [rows[j-r] for j in sorted(clauses)]
        templates = tuple(local_completion(patch_rows,variables,b) for b in (0,1))
        if None in templates:
            raise ValueError("missing local extension")
        details.append((ports[0],templates))
        for v in ports:
            terminal_graph[v].update(ports)
        outside.difference_update(variables)
        external.difference_update(clauses)
    groups = components(terminal_graph,outside)
    labels = {v:i for i,group in enumerate(groups) for v in group}
    counts = Counter(tuple(sorted(labels[v] for v in rows[j-r])) for j in external)
    if any(n%3 for n in counts.values()) or any(len(group)!=9 for group in groups):
        raise ValueError("unmatched tripled rows or terminal groups")
    reduced = tuple(row for row,n in sorted(counts.items()) for _ in range(n//3))
    validate(reduced)

    def extend(selected):
        answer = {v for v,i in labels.items() if i in selected}
        for v,templates in details:
            answer.update(templates[labels[v] in selected])
        return answer
    return reduced,extend
