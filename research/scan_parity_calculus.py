"""Generate and independently replay polynomial-calculus refutations over F2.

Monomials retain repeated variables. The only inference rules are polynomial
addition and multiplication by one variable. Input lines cite the unchanged CNF.
"""

from functools import reduce
from operator import xor
from scan_tseitin_graph import DEAD, EVEN, ODD

ONE = frozenset([()])
ZERO = frozenset()


def times_var(poly, var):
    return frozenset(tuple(sorted(m + (var,))) for m in poly)


def axiom_polynomial(clause):
    # A clause is a set of literals; repeated padding literals count once.
    poly = ONE
    for literal in sorted(set(clause)):
        new = times_var(poly, abs(literal))
        poly = (poly ^ new) if literal > 0 else new
    return poly


def linear(variables, constant=0):
    return reduce(
        xor, (frozenset([(v,)]) for v in variables), ONE if constant else ZERO
    )


def replay(cnf, instructions, result):
    polys = []
    bound = max((abs(x) for c in cnf for x in c), default=0)
    for op, *args in instructions:
        if op == "input":
            (index,) = args
            assert 0 <= index < len(cnf)
            value = axiom_polynomial(cnf[index])
        elif op == "add":
            a, b = args
            assert 0 <= a < len(polys) and 0 <= b < len(polys)
            value = polys[a] ^ polys[b]
        elif op == "mul":
            a, var = args
            assert 0 <= a < len(polys) and 1 <= var <= bound
            value = times_var(polys[a], var)
        else:
            raise ValueError(op)
        polys.append(value)
    assert 0 <= result < len(polys) and polys[result] == ONE
    degree = max((len(m) for p in polys for m in p), default=0)
    return len(polys), sum(map(len, polys)), degree


class Calculus:
    def __init__(self, cnf):
        self.cnf = cnf
        self.instructions = []
        self.polys = []
        self.seen = {}
        self.input_cache = {}

    def store(self, step, poly):
        if poly not in self.seen:
            self.seen[poly] = len(self.polys)
            self.instructions.append(step)
            self.polys.append(poly)
        return self.seen[poly]

    def ax(self, i):
        if i not in self.input_cache:
            self.input_cache[i] = self.store(
                ("input", i), axiom_polynomial(self.cnf[i])
            )
        return self.input_cache[i]

    def add(self, a, b):
        return self.store(("add", a, b), self.polys[a] ^ self.polys[b])

    def mul(self, a, var):
        return self.store(("mul", a, var), times_var(self.polys[a], var))

    def balanced(self, terms):
        terms = list(terms)
        if not terms:
            return self.add(self.ax(0), self.ax(0))
        while len(terms) > 1:
            parents = [self.add(a, b) for a, b in zip(terms[::2], terms[1::2])]
            if len(terms) % 2:
                parents.append(terms[-1])
            terms = parents
        return terms[0]

    def times_guard(self, line, bitvar, bit):
        product = self.mul(line, bitvar)
        return product if bit else self.add(line, product)

    def selector(self, line, flag, bitvar, bit):
        return self.times_guard(self.mul(line, flag), bitvar, bit)


def refute(pair, component):
    """Emit a PC proof on original trace clauses using one odd component."""
    if not component or sum(pair.charges[v] for v in component) % 2 != 1:
        raise ValueError("an odd component is required")
    if any((u in component) != (v in component) for u, v in pair.edges):
        raise ValueError("component has a crossing edge")
    m = pair.m
    cnf = pair.cnf()
    pc = Calculus(cnf)
    sums = []
    for side, rows in enumerate(pair.rows):

        def var(i, q):
            return 1 + m + 3 * (side * (m + 1) + i) + q

        base = side * (10 * m + 8)
        trans = base + 4 * (m + 1)
        final = trans + 6 * m
        dead = [None] * (m + 1)
        dead[m] = pc.ax(final + 1 + DEAD)
        for i in reversed(range(m)):
            d = var(i, DEAD)
            left = pc.ax(trans + 6 * i + 2 * DEAD)
            right = pc.ax(trans + 6 * i + 2 * DEAD + 1)
            dead[i] = pc.add(pc.add(left, right), pc.mul(dead[i + 1], d))
            assert pc.polys[dead[i]] == linear([d])
        # Exact linear partition of the two live states, derived in degree three.
        partition = []
        for i in range(m + 1):
            j = base + 4 * i
            zero_odd = pc.ax(j + 1)
            line = pc.balanced(
                [
                    pc.ax(j),
                    zero_odd,
                    pc.ax(j + 2),
                    pc.ax(j + 3),
                    pc.mul(zero_odd, var(i, DEAD)),
                    dead[i],
                ]
            )
            assert pc.polys[line] == linear([var(i, EVEN), var(i, ODD)], 1)
            partition.append(line)
        first_odd = pc.add(pc.mul(pc.ax(final), var(0, ODD)), pc.ax(base + 1))
        assert pc.polys[first_odd] == linear([var(0, ODD)])
        previous_boundary = first_odd
        start = 0
        for block, end in enumerate(pair.ends[side]):
            selected = (
                block in component if side == 0 else pair.edges[block][0] in component
            )
            if selected:
                sums.append(previous_boundary)
            for i in range(start, end):
                last = i + 1 == end
                if not selected and not last:
                    continue
                coordinate, columns = rows[i]
                bitvar = coordinate + 1
                next_odd = var(i + 1, ODD)
                apply_odd = []
                invalid = []
                for q in (EVEN, ODD):
                    flag = var(i, q)
                    for bit in (0, 1):
                        gate = pc.ax(trans + 6 * i + 2 * q + bit)
                        dest = columns[bit][q]
                        if dest == EVEN:
                            # Replace (1 + next-even) in the gate by next-odd.
                            adjust = pc.selector(partition[i + 1], flag, bitvar, bit)
                            apply_odd.append(pc.add(gate, adjust))
                        elif dest == ODD:
                            apply_odd.append(gate)
                        else:
                            # An impossible selector s_q*g_b equals zero.
                            adjust = pc.selector(dead[i + 1], flag, bitvar, bit)
                            blocked = pc.add(gate, adjust)
                            invalid.append(blocked)
                            apply_odd.append(pc.mul(blocked, next_odd))
                apply_odd.append(pc.mul(partition[i], next_odd))
                live_result = pc.balanced(apply_odd)
                if last:
                    assert pc.polys[live_result] == linear([next_odd])
                    previous_boundary = live_result
                    charge = pair.charges[block] if side == 0 else 0
                    invalid.append(pc.times_guard(partition[i], bitvar, 1 - charge))
                    parity = pc.balanced(invalid)
                    assert pc.polys[parity] == linear([var(i, ODD), bitvar], charge)
                    row_line = pc.add(parity, live_result)
                else:
                    charge = 0
                    row_line = pc.add(live_result, pc.mul(partition[i], bitvar))
                assert pc.polys[row_line] == linear(
                    [var(i, ODD), bitvar, next_odd], charge
                )
                if selected:
                    sums.append(row_line)
            if selected:
                sums.append(previous_boundary)
            start = end
    result = pc.balanced(sums)
    assert pc.polys[result] == ONE
    return pc.instructions, result
