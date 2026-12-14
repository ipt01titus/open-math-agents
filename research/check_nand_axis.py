"""Independent exhaustive checks for small axis scans and masked blocks."""
from itertools import combinations, product
from collections import Counter


def online(word, r, masks):
    # A slot key is the address with every other group set to zero.
    values, good = {}, True
    for i in range(1 << r):
        bit = (word >> i) & 1
        if i == 0 or any(i & mask == i for mask in masks):
            values[i] = bit
        expected = values[0]
        for mask in masks:
            assert i & mask <= i
            expected ^= values[i & mask] ^ values[0]
        good &= expected == bit
    return good, tuple(sorted(values.items()))


def all_xors(r, masks):
    # Generate the family directly, independently of online prediction.
    result = {0}
    for mask in masks:
        axis = [i for i in range(1 << r) if i & mask == i]
        cells = [sum(1 << j for j in range(1 << r) if j & mask == i) for i in axis]
        tables = {sum(v for flag, v in zip(flags, cells) if flag)
                  for flags in product((0, 1), repeat=len(cells))}
        result = {x ^ y for x in result for y in tables}
    return result


def scan_check(r, masks):
    grouped = all_xors(r, masks)
    counts = Counter()
    accepted = set()
    for word in range(1 << (1 << r)):
        state = online(word, r, masks)
        counts[state] += 1
        if state[0]:
            accepted.add(word)
    # With no groups the empty XOR is zero. The origin-based predictor
    # accepts both constant words and still isolates the zero word.
    if masks:
        assert accepted == grouped
    else:
        assert grouped == {0}
        assert accepted == {0, (1 << (1 << r))-1}
    assert all(counts[online(x, r, masks)] == 1 for x in grouped)
    return sum(counts.values())


def face_check(r, z):
    # Every assignment of control coordinates, then every nonzero masked block.
    N, checks = 1 << r, 0
    for chosen in combinations(range(r), z):
        guard = sum(1 << j for j in chosen)
        data = [i for i in range(N) if not i & guard]
        axes = [i for i in range(1,N) if bin(i).count('1') < z]
        pairs = [(a,b) for a,b in combinations(axes,2) if not a & b]
        layouts = [(a,) for a in axes] + pairs + [tuple(1 << j for j in range(r))]
        for x in range(1, 1 << len(data)):
            X = sum(((x >> j) & 1) << i for j,i in enumerate(data))
            # Reconstruct the payload from the parities along the control lines.
            parity = [sum((X >> i) & 1 for i in range(N) if i & ~guard == y) % 2
                      for y in data]
            assert sum(v << i for i,v in enumerate(parity)) == x
            for masks in layouts:
                assert not online(X,r,masks)[0]
                checks += 1
    return checks


def budget():
    # A finite instance with nontrivial synthesis savings, avoiding gigantic powers.
    R = 1 << 20
    n, z = 2*R, R//2
    r = R-z
    a, b, s = 10, 44, 30
    B = ((1 << a)+s-1)//s
    g, w = 1100, 100
    T = 1 << (a+b)
    cost = (1+B*(1 << s))*(4*(1 << a)-4)+(1 << b)*B+4*(1 << b)-4
    total = g*(cost+4)+2+3*z+5
    K = 1+g*(T-1)-T*w
    assert g*(a+b) <= r and B*s >= 1 << a and K > 1
    assert 8*total <= n**3 and (R+2+total).bit_length() <= 4*(R+1)
    p = d = t = R**4
    # charge(L) <= 2^(2+2*R) whenever L+1 <= 2^R.
    assert (p+1)*((1 << (r-w))+1)+(2+2*R)*d+t < 1 << r
    return total, K


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without optimization')
    print('Inputs checked against direct enumeration', sum(scan_check(*case) for case in
          [(4,(3,12)),(4,(5,10)),(4,(1,2,4)),(3,(1,2,4)),(3,(6,)),(3,())]))
    print('Masked word and layout checks', face_check(4,2)+face_check(5,3))
    print('Finite example (gates, K)', budget())
