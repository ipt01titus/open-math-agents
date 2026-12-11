"""Reproduce the exact numerical example in collatz_parameter_obstruction.md.

Python 3.8+, standard library only. The finite search below starts at
time zero and does not rely on the obstruction theorem to skip any time.
"""
from collections import defaultdict

M = 19683
Q = 27648
PREFIX = 10
FORWARD_TABLE = 13
COMPARISON_LIMIT = 57


def start(t):
    return Q*t-10


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def iterate(x, steps):
    for _ in range(steps):
        x = step(x)
    return x


def parameter(p, d, a, b):
    binary = 2**a
    ternary = 3**b
    offset = 4*pow(M, -1, binary) % binary
    lift = (p*pow(d, -1, ternary)-offset)*pow(binary, -1, ternary) % ternary
    t = offset + binary*lift
    assert (M*t-4) % binary == (d*t-p) % ternary == 0
    return t


def build_tables():
    # For u=s+2^k*l the k-step endpoint from M*u-5 is z+M*3^h*l.
    tables = [defaultdict(list) for _ in range(FORWARD_TABLE+1)]
    for k, table in enumerate(tables):
        for s in range(1, 2**k+1):
            z, h = M*s-5, 0
            for _ in range(k):
                h += z % 2
                z = step(z)
            table[h, z % (M*3**h)].append((s, z))
    return tables


def lookup(z, k, t, tables):
    for h in range(k+1):
        modulus = M*3**h
        for s, base in tables[k].get((h, z % modulus), ()):
            u = s + 2**k*((z-base)//modulus)
            if 1 <= u < t:
                return u
    return None


def find_comparison(endpoint, t, tables):
    # For times before 10, all N(u) follow the same parity prefix.
    base, stride = start(1), Q
    for j in range(PREFIX):
        offset, remainder = divmod(endpoint-base, stride)
        if remainder == 0 and 0 <= offset < t-1:
            return j, offset+1
        assert stride % 2 == 0
        stride = stride*(3 if base % 2 else 1)//2
        base = step(base)
    assert (base, stride) == (M-5, M)

    budget = COMPARISON_LIMIT-PREFIX
    max_shifted = M*(t-1)-4
    if 2**budget*(endpoint+1) > max_shifted*3**budget:
        return None
    for k in range(FORWARD_TABLE):
        u = lookup(endpoint, k, t, tables)
        if u is not None:
            return PREFIX+k, u

    # Every remaining path decomposes into the first 13 forward steps
    # after time 10 and a suffix enumerated in reverse. Each inverse
    # step multiplies x+1 by at least 2/3, giving a safe pruning test.
    stack = [(endpoint, 0)]
    while stack:
        z, depth = stack.pop()
        remaining = budget-depth
        if z % 3 == 0 or 2**remaining*(z+1) > max_shifted*3**remaining:
            continue
        u = lookup(z, FORWARD_TABLE, t, tables)
        if u is not None:
            return PREFIX+depth+FORWARD_TABLE, u
        if remaining > FORWARD_TABLE:
            stack.append((2*z, depth+1))
            if z % 3 == 2:
                stack.append(((2*z-1)//3, depth+1))
    return None


if __name__ == "__main__":
    rows = [(1, 2**e) for e in range(6)] + [(3, 4), (3, 8)]
    parents = sorted(parameter(p, d, 14, 2) for p, d in rows)
    assert parents == [9004, 25388, 41772, 58156, 74540, 90924, 107308, 123692]
    t = parameter(1, 1, 437, 57)
    assert t.bit_length() == 527 and 3**(437-57) >= 2**(658-57)
    tables = build_tables()
    x = start(t)
    for i in range(4741):
        hit = find_comparison(x, t, tables)
        if hit is not None:
            j, u = hit
            assert 0 < u < t and iterate(start(u), j) == x
            break
        x = step(x)
    else:
        raise AssertionError("Expected a meeting")
    assert (i, j) == (1842, 41)
    x, total = start(t), 0
    while x != 1:
        x = step(x)
        total += 1
        assert total <= 4740
    assert total == 4740
    print("Parent classes:", parents)
    print("Parameter:", t)
    print("First forward meeting time:", i)
    print("Comparison time and smaller parameter:", j, u)
    print("First visit to 1:", total)
