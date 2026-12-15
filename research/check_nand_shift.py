#!/usr/bin/env python3
"""Independent finite tests for PNPNandShift*. Only Python's standard library."""
from itertools import combinations


def positions(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def bit(s, i):
    return s >> i & 1


def mark(s, q):
    left = s & ((1 << q) - 1)
    right = (s >> q) & ((1 << q) - 1)
    flags = (s >> (2*q)) & ((1 << q) - 1)
    for shift in positions(flags):
        rotated = ((right >> shift) | (right << (q-shift))) & ((1 << q) - 1)
        if rotated != left:
            return 0
    return 1


def check_cuts():
    count = 0
    entries = 0
    for q in range(1, 8):
        for lefts in combinations(range(2*q), q):
            count += 1
            c = sum(1 << i for i in lefts)
            shifts = [[(i, q+(i+s) % q) for i in range(q)
                       if bit(c, i) != bit(c, q+(i+s) % q)] for s in range(q)]
            s = max(range(q), key=lambda h: len(shifts[h]))
            pairs = shifts[s]
            assert 2*len(pairs) >= q
            if q <= 5:
                points = [(1 << (2*q+s)) | sum((1 << a) + (1 << b)
                           for i, (a, b) in enumerate(pairs) if bit(u, i))
                          for u in range(1 << len(pairs))]
                for i, x in enumerate(points):
                    for j, y in enumerate(points):
                        z = (x & c) | (y & ~c)
                        assert mark(z, q) == (i == j)
                        entries += 1
    assert count == 4706
    return count, entries


def covering(s, w, table):
    indices = list(positions(s))
    for k, i in enumerate(indices):
        for j in indices[k:]:
            base = (1 << w) | (1 << i) | (1 << j)
            if not any(table[base | (1 << t)] for t in indices):
                return False
    return True


def check_cover():
    count = 0
    for q in range(1, 5):
        w = 3*q
        table = [0]*(1 << w) + [mark(s, q) for s in range(1 << w)]
        for s in range(1 << w, 2 << w):
            assert covering(s, w, table) == bool(table[s])
            count += 1
    return count


def anf_size(table, n):
    # Minimal mask is the union of positive inputs. Clear all other variables.
    active = 0
    for i, val in enumerate(table):
        if val:
            active |= i
    vals = bytearray(table)
    for k in positions(active):
        step = 1 << k
        for i in range(step, 1 << n, step*2):
            for j in range(i, i+step):
                vals[j] ^= vals[j-step]
    return sum(vals)


def circuit(q):
    # Arguments are wire numbers starting after two constants.
    gates = []
    n = 2*(3*q+1)+7
    def nand(x, y):
        gates.append((x, y))
        return 2+n+len(gates)-1

    def conj(x, y):
        t = nand(x, y)
        return nand(t, t)

    def mux(c, yes, no):
        return nand(nand(nand(c, c), no), nand(c, yes))

    def layer(start, end):
        test = 1
        for s in range(q):
            for i in range(q):
                x = start+i
                y = start+q+(i+s) % q
                a = nand(x, y)
                diff = nand(nand(x, a), nand(y, a))
                test = conj(test, nand(start+2*q+s, diff))
        return mux(start+3*q, test, end)

    addr = 2+2*(3*q+1)
    term = mux(addr+5, 1, addr+6)
    for k in range(5):
        term = conj(term, addr+k)
    last = layer(2, layer(2+3*q+1, term))
    assert last == 1+n+len(gates)
    assert len(gates) == 14*q*q+22
    return n, gates

def nested(s, q, payload):
    if bit(s, 3*q):
        return mark(s, q)
    s >>= 3*q+1
    if bit(s, 3*q):
        return mark(s, q)
    s >>= 3*q+1
    return int((s & 31) == 31 and (bit(s, 5) or bit(payload, bit(s, 6))))


def check_double():
    n, gates = circuit(1)
    assert n == 15
    tables = [bytearray(nested(i, 1, p) for i in range(1 << n)) for p in range(4)]
    for i, wanted in enumerate(tables[2]):
        wires = [0, 1] + [bit(i, k) for k in range(n)]
        for a, b in gates:
            wires.append(1 ^ (wires[a] & wires[b]))
        assert wires[-1] == wanted
    # Compare all cached values. The quantified cover test is then identical.
    assert len({bytes(x) for x in tables}) == 4
    for s in range(1 << n):
        if bin(s).count("1") <= 4:
            assert len({x[s] for x in tables}) == 1
    minimum = 1 << n
    for w in range(n):
        for x in tables:
            off = bytearray(val if not bit(i,w) else 0 for i,val in enumerate(x))
            minimum = min(minimum, anf_size(off,n))
        if w in (3,7):
            assert all(len({x[i] for x in tables}) == 1 for i in range(1 << n) if bit(i,w))
        else:
            body = ((1 << n)-1) ^ (1 << 3) ^ (1 << 7)
            assert bit(body,w)
            for x in tables:
                assert x[body] and not covering(body,w,x)
    assert minimum >= 2
    tail = []
    for x in tables:
        # S with a switch set are determined by the common low-weight cache.
        tail.append(bytes(val if not (bit(i,3) or bit(i,7)) else 0 for i,val in enumerate(x)))
    assert len(set(tail)) == 4
    for q in range(2, 9):
        circuit(q)
    return len(gates), len(tables[0]), minimum, [anf_size(x,n) for x in tail]


if __name__ == "__main__":
    print("Balanced cuts and diagonal matrix entries", *check_cuts())
    print("Single marker coverage checks", check_cover())
    print("Gates, direct evaluations, minimum single projection, double projection sizes",
          *check_double())

