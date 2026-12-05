"""Signed exact-one SAT. Literals are signed nonzero integer names; rows count positions."""
from collections import defaultdict, deque
from itertools import product


def occurrences(rows):
    by_name = defaultdict(list)
    for row, clause in enumerate(rows):
        for lit in clause:
            if lit == 0:
                raise ValueError("use nonzero literals")
            by_name[abs(lit)].append((row, lit > 0))
    return by_name


def component_equations(rows, by_name, high):
    parent = list(range(len(rows)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for ports in by_name.values():
        if len(ports) == 2:
            a, b = ports
            parent[find(a[0])] = find(b[0])
    roots = [find(i) for i in range(len(rows))]
    free = {roots[ports[0][0]] for ports in by_name.values() if len(ports) == 1}
    equations = {}
    high_index = {v: i for i, v in enumerate(high)}
    for i, row in enumerate(rows):
        root = roots[i]
        if root in free:
            continue
        mask, rhs = equations.get(root, (0, 0))
        rhs ^= 1
        for lit in row:
            rhs ^= lit < 0
            if abs(lit) in high_index:
                mask ^= 1 << high_index[abs(lit)]
        equations[root] = mask, rhs
    return list(equations.values())


def reduce_equations(equations):
    """Echelon form with highest set bit as pivot, or None for an inconsistent system."""
    basis = {}
    for mask, rhs in equations:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = mask, rhs
                break
            prev, parity = basis[pivot]
            mask ^= prev
            rhs ^= parity
        if not mask and rhs:
            return None
    return basis


def high_vectors(width, basis):
    free = [j for j in range(width) if j not in basis]
    pivots = sorted(basis.items())
    for bits in product((0, 1), repeat=len(free)):
        vector = sum(bit << j for bit, j in zip(bits, free))
        for pivot, (mask, rhs) in pivots:
            value = (bin(mask & vector).count("1") & 1) ^ rhs
            vector |= value << pivot
        yield vector


def maximum_matching(adj):
    """Unweighted Edmonds augmenting paths with blossom contraction, O(V^3)."""
    n = len(adj)
    mate = [-1] * n

    def augment(root):
        base = list(range(n))
        prev = [-1] * n
        outer = {root}
        queue = deque([root])

        def ancestor(v, w):
            seen = set()
            while True:
                v = base[v]
                seen.add(v)
                if mate[v] == -1:
                    break
                v = prev[mate[v]]
            while base[w] not in seen:
                w = prev[mate[base[w]]]
            return base[w]

        def mark(v, stop, child, blossom):
            while base[v] != stop:
                blossom.update((base[v], base[mate[v]]))
                prev[v] = child
                child = mate[v]
                v = prev[child]

        while queue:
            v = queue.popleft()
            for w in adj[v]:
                if base[v] == base[w] or mate[v] == w:
                    continue
                if w == root or (mate[w] != -1 and prev[mate[w]] != -1):
                    head = ancestor(v, w)
                    blossom = set()
                    mark(v, head, w, blossom)
                    mark(w, head, v, blossom)
                    for i in range(n):
                        if base[i] in blossom:
                            base[i] = head
                            if i not in outer:
                                outer.add(i)
                                queue.append(i)
                elif prev[w] == -1:
                    prev[w] = v
                    if mate[w] == -1:
                        while w != -1:
                            parent = prev[w]
                            following = mate[parent]
                            mate[w], mate[parent] = parent, w
                            w = following
                        return
                    partner = mate[w]
                    outer.add(partner)
                    queue.append(partner)

    for vertex in range(n):
        if mate[vertex] == -1:
            augment(vertex)
    return mate


def matching_extension(rows, by_name, fixed):
    covered = [sum(fixed[abs(lit)] == (lit > 0) for lit in row if abs(lit) in fixed)
               for row in rows]
    if any(count > 1 for count in covered):
        return None
    adj = []

    def node():
        adj.append([])
        return len(adj) - 1

    def edge(v, w):
        adj[v].append(w)
        adj[w].append(v)

    low = {v: ports for v, ports in by_name.items() if v not in fixed}
    bridges = defaultdict(list)
    decoder = {}
    for side in range(2):
        clause = [None if count else node() for count in covered]
        for v, positions in low.items():
            pins = []
            for row, sign in positions:
                pin = node()
                pins.append(pin)
                if clause[row] is not None:
                    edge(pin, clause[row])
                if side == 0 and len(pins) == 1:
                    decoder[v] = pin, clause[row], sign
            if len(pins) == 1:
                bridges[v].append(pins[0])
            elif len(pins) == 2 and positions[0][1] == positions[1][1]:
                edge(*pins)
            elif len(pins) == 2:
                center = node()
                for pin in pins:
                    edge(center, pin)
            else:
                raise ValueError("all non-fixed variables must have degree at most two")
    for twins in bridges.values():
        edge(*twins)
    mate = maximum_matching(adj)
    if -1 in mate:
        return None
    result = dict(fixed)
    for v, (pin, clause, sign) in decoder.items():
        result[v] = sign if mate[pin] == clause else not sign
    return result


def solve(rows):
    by_name = occurrences(rows)
    high = sorted(v for v, ports in by_name.items() if len(ports) >= 3)
    basis = reduce_equations(component_equations(rows, by_name, high))
    if basis is None:
        return None
    for vec in high_vectors(len(high), basis):
        fixed = {v: bool((vec >> i) & 1) for i, v in enumerate(high)}
        answer = matching_extension(rows, by_name, fixed)
        if answer is not None:
            return answer
    return None


def affine_forms(width, basis):
    """For each variable return its free-bit coefficient mask and affine constant."""
    forms = []
    for i in range(width):
        if i not in basis:
            forms.append((1 << i, 0))
            continue
        row, value = basis[i]
        lower = row ^ (1 << i)
        mask = 0
        while lower:
            bit = lower & -lower
            other_mask, other_value = forms[bit.bit_length()-1]
            mask ^= other_mask
            value ^= other_value
            lower ^= bit
        forms.append((mask, value))
    return forms


def binary_affine_branch(rows, names, index, forms):
    """Return (resolved, witness). Different nonconstant masks denote Boolean classes."""
    from pnp_joint_rewrite_check import two_sat

    classes = {m: j for j, m in enumerate(sorted({m for m, _ in forms if m}))}
    clauses = []
    for row in rows:
        signed_forms = [(forms[index[abs(lit)]][0], forms[index[abs(lit)]][1] ^ (lit < 0))
                        for lit in row]
        local = sorted({m for m, _ in signed_forms if m})
        if len(local) > 2:
            return False, None
        for bits in product((0, 1), repeat=len(local)):
            values = dict(zip(local, bits))
            count = sum(values.get(m, 0) ^ c for m, c in signed_forms)
            if count == 1:
                continue
            if not local:
                return True, None
            forbidden = [2*classes[m] + (1-bit) for m, bit in zip(local, bits)]
            clauses.append((forbidden[0], forbidden[-1]))
    word = two_sat(len(classes), clauses)
    if word is None:
        return True, None
    values = {m: (word >> j) & 1 for m, j in classes.items()}
    return True, {v: bool(values.get(m, 0) ^ c) for v, (m,c) in zip(names, forms)}


def try_affine_split(rows):
    """Certify SAT, UNSAT, or unknown by trying one input variable as a selector."""
    from collections import Counter

    names = sorted(occurrences(rows))
    index = {v: j for j,v in enumerate(names)}
    equations = []
    for row in rows:
        mask, rhs = 0, 1
        for lit in row:
            mask ^= 1 << index[abs(lit)]
            rhs ^= lit < 0
        equations.append((mask,rhs))
    width = len(names)
    basis = reduce_equations(equations)
    if basis is None:
        return True, None
    forms = affine_forms(width, basis)
    resolved, answer = binary_affine_branch(rows,names,index,forms)
    if resolved:
        return True, answer
    # Equal linear parts give the same partition even for opposite constants.
    frequency = Counter(m for m,_ in forms if m)
    representative = {m: i for i,(m,_) in enumerate(forms) if m}
    for mask, _ in frequency.most_common():
        i = representative[mask]
        decided = True
        for bit in (0,1):
            branch = reduce_equations(equations + [(1 << i,bit)])
            if branch is None:
                continue
            ready, answer = binary_affine_branch(rows,names,index,affine_forms(width,branch))
            if answer is not None:
                return True, answer
            decided &= ready
        if decided:
            return True, None
    return False, None


def solve_adaptive(rows):
    resolved, answer = try_affine_split(rows)
    return answer if resolved else solve(rows)
