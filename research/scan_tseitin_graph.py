"""Incidence-word encoding of subcubic parity constraints in two three-state scans."""

from itertools import product
from scan_rows_to_3sat import clause_at, clause_count

EVEN, ODD, DEAD = range(3)


class ParityPair:
    def __init__(self, edges, charges):
        self.edges = list(edges)
        self.charges = tuple(charges)
        if any(c not in (0, 1) for c in self.charges):
            raise ValueError("charges must be bits")
        self.vertices = [[] for _ in self.charges]
        for e, (u, v) in enumerate(self.edges):
            if u == v or not (0 <= u < len(charges) and 0 <= v < len(charges)):
                raise ValueError("invalid edge")
            self.vertices[u].append(2 * e)
            self.vertices[v].append(2 * e + 1)
        if any(len(block) != 3 for block in self.vertices):
            raise ValueError("three incidences required at every vertex")
        self.blocks = (self.vertices, [[2 * e, 2 * e + 1] for e in range(len(edges))])
        self.rows = ([], [])
        self.ends = ([], [])
        for side, blocks in enumerate(self.blocks):
            for block_id, block in enumerate(blocks):
                charge = self.charges[block_id] if side == 0 else 0
                for pos, coordinate in enumerate(block):
                    last = pos + 1 == len(block)

                    def column(bit):
                        if last:
                            return tuple(
                                EVEN if (q ^ bit) == charge else DEAD
                                for q in (EVEN, ODD)
                            ) + (DEAD,)
                        return (bit, bit ^ 1, DEAD)

                    self.rows[side].append((coordinate, (column(0), column(1))))
                self.ends[side].append(len(self.rows[side]))
        self.m = 2 * len(edges)

    def cnf(self):
        return [
            clause_at(
                self.m,
                lambda side, i: self.rows[side][i],
                (EVEN, EVEN),
                ({EVEN}, {EVEN}),
                j,
            )
            for j in range(clause_count(self.m))
        ]

    def accepts(self, word):
        for rows in self.rows:
            q = EVEN
            for i, columns in rows:
                q = columns[word[i]][q]
            if q != EVEN:
                return False
        return True

    def solve(self):
        """Return (word, None) or (None, an odd connected component)."""
        seen = set()
        assignment = [0] * len(self.edges)
        demand = list(self.charges)
        for root in range(len(self.vertices)):
            if root in seen:
                continue
            seen.add(root)
            parent = {}
            order = [root]
            for u in order:
                for incidence in self.vertices[u]:
                    edge = incidence // 2
                    v = self.edges[edge][1 - incidence % 2]
                    if v not in seen:
                        seen.add(v)
                        parent[v] = (u, edge)
                        order.append(v)
            for v in reversed(order[1:]):
                u, edge = parent[v]
                assignment[edge] = demand[v]
                demand[u] ^= demand[v]
            if demand[root]:
                return None, frozenset(order)
        return tuple(x for x in assignment for _ in range(2)), None

    def projection(self):
        """DIMACS variable -> positive/negative edge literal or a Boolean constant."""
        projected = {i + 1: i // 2 + 1 for i in range(self.m)}

        def flags(side, i, odd):
            base = 1 + self.m + 3 * (side * (self.m + 1) + i)
            projected[base] = not odd if type(odd) is bool else -odd
            projected[base + 1] = odd
            projected[base + 2] = False

        for side, blocks in enumerate(self.blocks):
            i = 0
            flags(side, 0, False)
            for v, block in enumerate(blocks):
                flags(side, i + 1, block[0] // 2 + 1)
                if side == 0:
                    last = block[2] // 2 + 1
                    flags(side, i + 2, -last if self.charges[v] else last)
                i += len(block)
                flags(side, i, False)
        return projected

    def source_clauses(self):
        clauses = set()
        for v, block in enumerate(self.vertices):
            for bits in product((0, 1), repeat=3):
                if sum(bits) % 2 != self.charges[v]:
                    clauses.add(
                        frozenset(
                            (i // 2 + 1) * (-1 if bit else 1)
                            for i, bit in zip(block, bits)
                        )
                    )
        return clauses


def simplify(clause, substitution):
    result = set()
    for signed in clause:
        value = substitution[abs(signed)]
        if type(value) is bool:
            if value == (signed > 0):
                return None
        else:
            literal = value if signed > 0 else -value
            if -literal in result:
                return None
            result.add(literal)
    return frozenset(result)
