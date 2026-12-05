"""Realize cubic Vertex Cover as the minimum common strong mask for two width-3 scans."""
from collections import defaultdict

from check_clock_scans import Layer, Scan

IGNORE = ((0,0), (1,1), (2,2))
START = ((0,0), (1,2), (1,2))
DUMMY = ((0,0), (1,2), (2,2))
NEXT = ((0,0), (0,2), (1,2))


def colored_subdivision(n, edges):
    """Twice-subdivide every edge. Color local stubs with at most two of either color."""
    edges = [tuple(sorted(e)) for e in edges]
    if len(set(edges)) != len(edges):
        raise ValueError("parallel edges")
    incident = [[] for _ in range(n)]
    for i,(u,v) in enumerate(edges):
        if not (0 <= u < v < n):
            raise ValueError("expected a simple loop-free graph")
        incident[u].append(i)
        incident[v].append(i)
    if any(len(group)>3 for group in incident):
        raise ValueError("the input graph must have maximum degree three")
    stub = {(v,e): int(j == 2) for v,group in enumerate(incident) for j,e in enumerate(group)}
    colored = []
    for e,(u,v) in enumerate(edges):
        a,b = n+2*e,n+2*e+1
        color = stub[u,e]
        colored.extend(((u,a,color),(a,b,1-color),(b,v,stub[v,e])))
    return n + 2*len(edges), colored


def forest_paths(edges):
    """Return each component as a directed traversal of its undirected path."""
    neighbors = defaultdict(list)
    for u,v,e in edges:
        neighbors[u].append((v,e))
        neighbors[v].append((u,e))
    if any(len(group)>2 for group in neighbors.values()):
        raise ValueError("branching component")
    seen, paths = set(), []
    for start,group in sorted(neighbors.items()):
        if len(group) != 1 or group[0][1] in seen:
            continue
        v, path = start, []
        while True:
            onward = [(t,e) for t,e in neighbors[v] if e not in seen]
            if not onward:
                break
            t,e = onward[0]
            seen.add(e)
            path.append((v,t,e))
            v = t
        paths.append(path)
    if len(seen) != len(edges):
        raise ValueError("cycle in a color class")
    return paths


def compile_cover(n, original):
    vertices, colored = colored_subdivision(n, original)
    size = vertices + len(colored)
    scans = []
    for which in (0,1):
        chosen = [(u,v,e) for e,(u,v,color) in enumerate(colored) if color == which]
        layers = []
        for path in forest_paths(chosen):
            layers.append(Layer(path[0][0], START))
            for _,v,e in path:
                layers.append(Layer(vertices+e, DUMMY))
                layers.append(Layer(v, NEXT))
        read = {l.occurrence for l in layers}
        layers.extend(Layer(i, IGNORE) for i in range(size) if i not in read)
        scans.append(Scan(1, tuple(layers)))
    triples = [(u,vertices+e,v) for e,(u,v,_) in enumerate(colored)]
    return scans, triples
