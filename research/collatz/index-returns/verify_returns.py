"""Reproduce the exact family intersections through joint clock 161 in Python 3."""
from collections import defaultdict
from math import gcd
from typing import NamedTuple

MODULUS = 3**63
STRIDE = 2**85 * MODULUS


def family(k):
    return 50815 + STRIDE * k


def step(n):
    return 3 * n + 1 if n % 2 else n // 2


def trajectory(n, clock):
    values = [n]
    for _ in range(clock):
        values.append(step(values[-1]))
    return values


class Cell(NamedTuple):
    # For every z >= 0 the family index period*z+residue has endpoint slope*z+base.
    period: int
    residue: int
    slope: int
    base: int

    def advance(self):
        split = 1 + self.slope % 2
        for bit in range(split):
            base = self.base + self.slope * bit
            slope = split * self.slope
            yield Cell(self.period * split, self.residue + self.period * bit,
                       3 * slope if base % 2 else slope // 2, step(base))

    def indices(self, start, stride):
        return self.residue + self.period * start, self.period * stride


def intersect(a, b):
    """Solve a.slope*i+a.base = b.slope*j+b.base, with i,j nonnegative."""
    common = gcd(a.slope, b.slope)
    difference = b.base - a.base
    if difference % common:
        return None
    di, dj = b.slope // common, a.slope // common
    i = difference // common * pow(dj, -1, di) % di if di > 1 else 0
    j = (a.slope * i - difference) // b.slope
    shift = max(0, (-j + dj - 1) // dj)
    return a.indices(i + di * shift, di), b.indices(j + dj * shift, dj)


def first_collisions():
    seen = defaultdict(list)
    cells = [Cell(1, 0, STRIDE, 50815)]
    for clock in range(162):
        hits = []
        for current in cells:
            assert current.slope > 0 and current.slope % MODULUS == 0
            bucket = seen[current.base % MODULUS]
            for old_clock, old in bucket:
                solution = intersect(current, old)
                if solution and solution[0] != solution[1]:
                    hits.append((clock, old_clock, *solution))
            # Visits at the same clock are compared once. Positive slope makes a
            # collision between two different indices inside a single cell impossible.
            bucket.append((clock, current))
        if hits:
            return sorted(hits)
        if clock < 161:
            cells = [child for cell in cells for child in cell.advance()]
    raise AssertionError("Expected a collision")


def verify_shift():
    end = trajectory(family(1), 1387)
    seed = trajectory(family(0), 280)
    assert end[1379] == seed[269] == 40 and end[1387] == 1
    assert end[1378] == 80 and 80 not in seed and seed[277:281] == [1, 4, 2, 1]
    # Check the whole two affine families by keeping the symbolic slope. The
    # parity of each constant is shared by all indices when the slope is even.
    def affine(slope, base, steps):
        for _ in range(steps):
            assert slope % 2 == 0
            slope = 3 * slope if base % 2 else slope // 2
            base = step(base)
        return slope, base
    assert affine(STRIDE, family(0), 138) == (3**116, 25463)
    assert affine(STRIDE * 2**831, family(1), 1379) == affine(
        STRIDE * (2**85 * 3**364), family(0), 269)
    assert 10**50 * 2**85 * 3**364 < 2**831


def lifting_exponent(y):
    """Compact exponent; a lift 2**e*y need not be materialized."""
    if y <= 0 or y % 3 == 0:
        raise ValueError("y must be positive and coprime to 3")
    e = 15
    modulus = 3
    if pow(2, e, modulus) * y % modulus != 25463 % modulus:
        e += 1
    period = 2
    for _ in range(115):
        modulus *= 3
        e = next(n for n in (e, e + period, e + 2 * period)
                 if pow(2, n, modulus) * y % modulus == 25463 % modulus)
        period *= 3
    assert e < period + 15
    return e


if __name__ == "__main__":
    verify_shift()
    for y in (1, 2, 4, 25463, 50815, 2**300 + 1):
        e = lifting_exponent(y)
        assert pow(2, e, 3**116) * y % 3**116 == 25463
    hits = first_collisions()
    assert hits == [
        (161, 158, (480940, 1048576), (360705, 786432)),
        (161, 159, (756062, 1048576), (1134093, 1572864)),
    ]
    print("First possible joint clock: 161. All unordered distinct-index intersections:")
    for clock_a, clock_b, (k, dk), (j, dj) in hits:
        print(f"  F^{clock_a}(A({k}+{dk}z)) = F^{clock_b}(A({j}+{dj}z)), z >= 0")
    print("First index 1 -> 0: exact target clock 1379; shifted contraction verified.")
