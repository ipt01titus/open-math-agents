"""Bit-addressable reduction of fixed-record 3-SAT to two explicit width-three scans."""

from itertools import product

ID = (0, 1, 2)
MARK = (0, 2, 2)
END = (0, 0, 1)
SELF, PREV, CROSS, TWIN, RIGHT, RIGHT2 = range(6)
PORTS = 6
ARITY = 4


def forbidden(inputs, predicate, output):
    """Clauses enforcing output = predicate(inputs), one per input tuple."""
    for bits in product((0, 1), repeat=len(inputs)):
        yield [(*wire, 1 - bit) for wire, bit in zip(inputs, bits)] + [
            (*output, int(predicate(*bits)))
        ]


class LocalScanPair:
    def __init__(self, clauses, key_bits, literal):
        """literal(clause,slot) reads one fixed-width input record (key,positive)."""
        if clauses < 0 or key_bits < 1:
            raise ValueError("invalid input dimensions")
        self.clauses, self.v, self.literal = clauses, key_bits, literal
        self.lanes = 1 << (max(1, 3 * clauses) - 1).bit_length()
        k = self.lanes.bit_length() - 1
        self.stages = 1 + k * (k + 1) // 2
        self.blocks = self.lanes * self.stages
        self.fields = 2 * key_bits + 3
        self.slots = (key_bits + 1) + 4 * (key_bits + 1) + (4 + 8 * key_bits + 1)
        self.group = self.slots * ARITY * PORTS
        self.payload = self.blocks * self.fields * self.group
        self.m = self.payload + self.blocks * self.slots
        self.w = self.m.bit_length()

    def schedule(self, stage):
        if not stage:
            return 0, 0
        level = 1
        while stage > level:
            stage -= level
            level += 1
        return 1 << (level - stage), 1 << level

    def neighbor(self, block, port, inverse=False):
        stage, lane = divmod(block, self.lanes)
        delta = -1 if inverse else 1
        if port in (PREV, CROSS):
            src_stage = (stage + 1) % self.stages if inverse else stage
            if port == CROSS:
                lane ^= self.schedule(src_stage)[0]
            stage = (stage - delta) % self.stages
        elif port == TWIN:
            lane ^= self.schedule(stage)[0]
        elif port in (RIGHT, RIGHT2):
            lane = (lane + delta * (1 if port == RIGHT else 2)) % self.lanes
        return stage * self.lanes + lane

    def clauses_at(self, block):
        s, j = divmod(block, self.lanes)
        v = self.v
        result = []
        if s == 0:
            key = self.literal(*divmod(j, 3))[0] if j < 3 * self.clauses else 0
            result += [[(SELF, i, (key >> i) & 1)] for i in range(v)]
            if j < 3 * self.clauses and j % 3 == 0:
                result += [
                    [
                        (port, v, self.literal(j // 3, z)[1])
                        for z, port in enumerate((SELF, RIGHT, RIGHT2))
                    ]
                ]
        if s:
            mask, _ = self.schedule(s)
            switch = (TWIN if j & mask else SELF, v + 1)
            for i in range(v + 1):
                for bit, port in ((0, PREV), (1, CROSS)):
                    result += [
                        [(*switch, 1 - bit), (port, i, 1 - value), (SELF, i, value)]
                        for value in (0, 1)
                    ]
        if s == self.stages - 1 and j + 1 < self.lanes:
            result.extend(
                forbidden([(SELF, v), (RIGHT, v)], lambda a, b: a == b, (SELF, v + 2))
            )
            for i in range(v):
                result.extend(
                    forbidden(
                        [(SELF, i), (RIGHT, i), (SELF, v + 2 + i)],
                        lambda a, b, ok: ok if a == b else a < b,
                        (SELF, v + 3 + i),
                    )
                )
            result.append([(SELF, 2 * v + 2, 1)])
        return result

    def clause(self, block, slot):
        clauses = self.clauses_at(block)
        c = clauses[slot] if slot < len(clauses) else [(SELF, 0, 0), (SELF, 0, 1)]
        return c + [c[-1]] * (ARITY - len(c))

    def unpack(self, coord):
        pos, h = divmod(coord, self.fields)
        pos, port = divmod(pos, PORTS)
        pos, tap = divmod(pos, ARITY)
        block, slot = divmod(pos, self.slots)
        return block, slot, tap, port, h

    def pack(self, block, slot, tap, port, h):
        return (
            ((block * self.slots + slot) * ARITY + tap) * PORTS + port
        ) * self.fields + h

    def row(self, side, index):
        if side not in (0, 1) or not 0 <= index < self.m:
            raise IndexError("invalid scan or row")
        if side == 0:
            length = ARITY * PORTS * self.fields
            clause, offset = divmod(index, length + 1)
            if offset == length:
                return self.payload + clause, (END, END)
            coord = clause * length + offset
            block, slot, tap, port, h = self.unpack(coord)
            p, field, sign = self.clause(block, slot)[tap]
            if (p, field) != (port, h):
                return coord, (ID, ID)
            return coord, ((ID, MARK) if sign else (MARK, ID))
        if index >= self.payload:
            return index, (ID, ID)
        owner_field, pos = divmod(index, self.group)
        owner, h = divmod(owner_field, self.fields)
        port, t = divmod(pos, self.slots * ARITY)
        slot, tap = divmod(t, ARITY)
        coord = self.pack(self.neighbor(owner, port, True), slot, tap, port, h)
        if pos == 0:
            return coord, ((0, 1, 1), (0, 2, 2))
        if pos + 1 == self.group:
            return coord, ((0, 1, 0), (0, 0, 1))
        return coord, ((0, 1, 0), (0, 0, 2))

    def bit_length(self):
        return 2 * self.w + 1 + 2 * self.m * (self.w + 12)

    def bit_at(self, index):
        """Unary width, zero, binary row count, then two arrays of fixed-width rows (MSB first)."""
        if not 0 <= index < self.bit_length():
            raise IndexError(index)
        w = self.w
        if index <= w:
            return int(index < w)
        index -= w + 1
        if index < w:
            return (self.m >> (w - 1 - index)) & 1
        cell, offset = divmod(index - w, w + 12)
        side, row = divmod(cell, self.m)
        coord, cols = self.row(side, row)
        if offset < w:
            return (coord >> (w - 1 - offset)) & 1
        digit, bit = divmod(offset - w, 2)
        return (cols[digit // 3][digit % 3] >> (1 - bit)) & 1

    def extension(self, values):
        """Reference witness on virtual fields, for verification only."""
        tile = [[0] * self.fields for _ in range(self.blocks)]
        v = self.v
        rows = []
        for j in range(self.lanes):
            key = self.literal(*divmod(j, 3))[0] if j < 3 * self.clauses else 0
            rows.append((key, int(values.get(key, False))))
        for s in range(self.stages):
            if s:
                mask, period = self.schedule(s)
                nxt = rows.copy()
                for j in range(self.lanes):
                    if j & mask:
                        continue
                    partner = j ^ mask
                    swap = (
                        rows[j][0] > rows[partner][0]
                        if not j & period
                        else rows[j][0] < rows[partner][0]
                    )
                    tile[s * self.lanes + j][v + 1] = int(swap)
                    if swap:
                        nxt[j], nxt[partner] = rows[partner], rows[j]
                rows = nxt
            for j, (key, value) in enumerate(rows):
                cell = tile[s * self.lanes + j]
                cell[:v] = [(key >> i) & 1 for i in range(v)]
                cell[v] = value
        for j in range(self.lanes - 1):
            cell = tile[(self.stages - 1) * self.lanes + j]
            key, value = rows[j]
            other, val2 = rows[j + 1]
            ok = value == val2
            cell[v + 2] = int(ok)
            for i in range(v):
                a, b = (key >> i) & 1, (other >> i) & 1
                ok = ok if a == b else a < b
                cell[v + 3 + i] = int(ok)
        return tile
