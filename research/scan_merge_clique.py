"""Parameterized reduction from Multicolored Clique to two width-three scans."""
from itertools import combinations
from scan_affine_intersection import Scan, IDENTITY

LEFT_SWAP = (1, 0, 2)
RIGHT_SWAP = (0, 2, 1)
COMPARE_END = (1, 0, 0)


def compile_clique(classes, edges, pattern=None):
    """Classes are sizes; edges (i,u,j,v) use i<j and zero-based local vertex names."""
    colors = range(len(classes))
    pattern = tuple(combinations(colors, 2)) if pattern is None else tuple(sorted(pattern))
    groups = {(i,): tuple(range(classes[i])) for i in colors}
    edges = set(edges)
    for i, j in pattern:
        groups[i,j] = tuple((u,v) for u in range(classes[i]) for v in range(classes[j])
                            if (i,u,j,v) in edges)
    first, second = [], []
    copies = {(g,j): [] for g in groups for j in range(len(groups[g]))}
    dummy = []

    def add(cols):
        i = len(first)
        first.append((i,cols))
        return i

    def comparison(left, right):
        positions = []
        for side, (group, projection) in enumerate((left,right)):
            for j, option in enumerate(groups[group]):
                key = option if projection is None else option[projection]
                positions.append((key, side, j, group))
        for _, side, j, group in sorted(positions):
            swap = (IDENTITY, RIGHT_SWAP if side else LEFT_SWAP)
            if j:
                copies[group,j-1].append(add(swap))
            copies[group,j].append(add(swap))
        dummy.append(add((COMPARE_END,COMPARE_END)))

    for i, j in pattern:
        for endpoint, color in enumerate((i,j)):
            vertex, edge = ((color,),None), ((i,j),endpoint)
            comparison(vertex,edge)
            comparison(edge,vertex)

    # State 0 means failure, 1 means before the threshold, 2 at/after it.
    start_option = ((0,1,0),(0,2,2))
    match_copy = ((0,1,0),(0,0,2))
    end_group = (0,0,1)
    for group, options in groups.items():
        for j in range(len(options)):
            anchor = add((IDENTITY,IDENTITY))
            copies[group,j].insert(0,anchor)
            second.append((anchor,start_option))
            second.extend((coord,match_copy) for coord in copies[group,j][1:])
        boundary = add((IDENTITY,IDENTITY))
        second.append((boundary,(end_group,end_group)))
    second.extend((coord,(IDENTITY,IDENTITY)) for coord in dummy)
    return (Scan(1,frozenset({1}),tuple(first)), Scan(1,frozenset({1}),tuple(second)),
            groups, copies)
