"""Exact certificate. Run with Python 3.8+ without -O. No dependencies."""
BASE = 2270107
MODULUS = 512 * 3**8


def step(x):
    return (3*x + 1)//2 if x % 2 else x//2


def check_meeting_time():
    """Every n=BASE+t*MODULUS, t>=0, has optimal common clock nine."""
    x = BASE
    shifted = BASE + MODULUS
    nodes = 0
    for i in range(9):
        # Each pair represents the endpoint y + t*s for all t>=0.
        ancestors = [(x, shifted-x)]
        for j in range(9):
            for y, s in ancestors:
                assert y >= BASE and s >= MODULUS
            nodes += len(ancestors)
            if j < 8:
                assert all(s % 3 == 0 for y, s in ancestors)
                doubles = [(2*y, 2*s) for y, s in ancestors]
                odds = [((2*y-1)//3, 2*s//3) for y, s in ancestors if y % 3 == 2]
                ancestors = doubles + odds
        x, shifted = step(x), step(shifted)
    assert nodes == 594
    for n, endpoint in [(BASE, x), (BASE+MODULUS, shifted)]:
        m = (9*n-3)//16
        assert 0 < m < n and 16*m == 9*n-3
        for _ in range(5):
            m = step(m)
        assert endpoint == m and 512*endpoint == 729*n+925
    # n varies by a multiple of 512, and m by a multiple of 32.
    # Both itineraries are fixed, so equality at two points is enough.


def delayed_descent(r):
    """Return one start in the class with exact first descent at j."""
    assert r >= 1
    j = (3**(6+r)).bit_length()
    word = [1, 1, 0, 1, 1, 1, 1, 0, 0] + [1]*r + [0]*(j-9-r)
    # After i chosen bits the endpoint is (a*n+b)/2^i.
    residue, a, b = 0, 1, 0
    for i, bit in enumerate(word):
        if ((a*residue+b) >> i) % 2 != bit:
            residue += 1 << i
        if bit:
            a, b = 3*a, 3*b + (1 << i)
        if i+1 < j:
            assert a > 1 << (i+1)
    assert a < 1 << j and residue % 512 == BASE % 512
    power = 1 << j
    q = 3**8
    n = 1 + q * ((residue-1)*pow(q, -1, power) % power)
    target = max(BASE, b//(power-a)+1)
    if n < target:
        stride = power*q
        n += ((target-n+stride-1)//stride)*stride
    assert (n-BASE) % MODULUS == 0
    x = n
    for i, bit in enumerate(word, 1):
        assert x % 2 == bit
        x = step(x)
        assert (x < n) == (i == j)
    return n, j


if __name__ == "__main__":
    check_meeting_time()
    for r in (1, 10, 40, 100):
        print(r, *delayed_descent(r))
