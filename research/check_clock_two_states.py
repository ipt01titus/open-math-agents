"""Intersection of two width-two, oblivious, read-once scans, in arbitrary orders."""
from itertools import product
from random import Random

from check_clock_scans import Layer, Scan


def reset_case(scan, last, n):
    """For each variable and its two possible values, a flip bit or None (forbidden)."""
    effects = [(0, 0)] * n
    for i, layer in enumerate(scan.layers):
        if i < last:
            continue
        options = []
        for bit in (0, 1):
            value_from_zero = layer.table[0][bit]
            is_reset = value_from_zero == layer.table[1][bit]
            options.append(value_from_zero if is_reset == (i == last) else None)
        effects[layer.occurrence] = tuple(options)
    return (scan.start if last == -1 else 0), effects


def nonempty(left, right):
    """The first scan has width two. The second may have any explicit finite width."""
    n = len(left.layers)
    ids = set(range(n))
    if (len(right.layers) != n or
            any({l.occurrence for l in s.layers} != ids for s in (left, right))):
        raise ValueError("each scan must use each identifier 0 through n-1 once")
    width = len(right.layers[0].table) if n else max(1, right.start + 1)
    for scan, bound in ((left, 2), (right, width)):
        if scan.start not in range(bound) or any(
                len(l.table) != bound or any(len(row) != 2 or any(b not in range(bound) for b in row)
                                            for row in l.table) for l in scan.layers):
            raise ValueError("invalid state in transition table")
    for last in range(-1, n):
        base, effects = reset_case(left, last, n)
        pairs = {(right.start, base)}
        for layer in right.layers:
            flips = effects[layer.occurrence]
            pairs = {(layer.table[state][bit], parity ^ flips[bit])
                     for state, parity in pairs for bit in (0, 1)
                     if flips[bit] is not None}
            if not pairs:
                break
        if any(state != 0 and parity == 1 for state, parity in pairs):
            return True
    return False


if __name__ == "__main__":
    tables = [((a, b), (c, d)) for a, b, c, d in product((0, 1), repeat=4)]
    cases = 0

    def check(left, right):
        global cases
        expected = any(left.accepts(w) and right.accepts(w)
                       for w in product((0, 1), repeat=len(left.layers)))
        assert nonempty(left, right) == expected
        cases += 1

    for a, b in product((0, 1), repeat=2):
        check(Scan(a, ()), Scan(b, ()))
        for x, y in product(tables, repeat=2):
            check(Scan(a, (Layer(0, x),)), Scan(b, (Layer(0, y),)))
    for a, b, c, d in product(tables, repeat=4):
        left = Scan(0, (Layer(0, a), Layer(1, b)))
        check(left, Scan(0, (Layer(0, c), Layer(1, d))))
        check(left, Scan(0, (Layer(1, c), Layer(0, d))))
    rng = Random(2471)
    for n in range(3, 10):
        for _ in range(100):
            def scan():
                order = rng.sample(range(n), n)
                return Scan(rng.randrange(2), tuple(Layer(i, rng.choice(tables)) for i in order))
            check(scan(), scan())
    print(f"{cases} two-state scanner pairs verified against brute force")
    mixed = 0
    for width in range(3, 10):
        for n in range(1, 10):
            for _ in range(15):
                def wide():
                    return tuple((rng.randrange(width), rng.randrange(width)) for _ in range(width))
                left = Scan(rng.randrange(2), tuple(Layer(i, rng.choice(tables))
                            for i in rng.sample(range(n), n)))
                right = Scan(rng.randrange(width), tuple(Layer(i, wide())
                             for i in rng.sample(range(n), n)))
                check(left, right)
                mixed += 1
    print(f"{mixed} additional mixed-width pairs verified against brute force")
