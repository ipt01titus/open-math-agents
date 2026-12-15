"""Finite two-odd-run checks for the first-crest family. Python 3.8+."""
def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def orbit_value(x, count):
    for _ in range(count):
        x = step(x)
    return x


def family(k):
    q = 3**k
    modulus = 2**(k+2)
    a = (-2*pow(4**k, -1, q)) % q
    # n=1+q*u, u=a mod q; force n+1=2^k*(3^k mod 4) mod 2^(k+2).
    lift = ((2**k*(q%4)-2-q*a)*pow(q*q, -1, modulus)) % modulus
    u = a + q*lift
    n = 1 + q*u
    m = 2**k*((2+4**k*u)//q)-1
    assert 0 < m < n and orbit_value(m, 3*k) == n
    assert orbit_value(n, k+2) == orbit_value((n-1)//2, k+1)
    return n


def two_run_ancestor(n, target):
    """Return a positive ancestor below n with <=2 odd runs, or None.

    Only used for target>=n. Leading halvings of the smaller start
    can be deleted. In forward order the remaining word has shape
    O^r E^f O^s E^e or O^s E^e. The number of odd steps is at most
    (1+log2(3))*log2(n) < (13/5)*bit_length(n): a run from x has
    at most log2(x+1) steps and its peak+1 is at most (x+1)^log2(3).
    The even count is smaller since target exceeds the smaller start.
    """
    assert target >= n
    bound = (13*n.bit_length()+4)//5
    for e in range(bound):
        quotient = (target << e) + 1
        s = 0
        while quotient % 3 == 0:
            s += 1
            quotient //= 3
            intermediate = (quotient << s) - 1
            if intermediate < n:
                return intermediate
            for f in range(1, bound-e):
                quotient2 = (intermediate << f) + 1
                r = 0
                while quotient2 % 3 == 0:
                    quotient2 //= 3
                    r += 1
                # Taking all possible odd inverses minimizes this ancestor.
                ancestor = (quotient2 << r) - 1
                if r and ancestor < n:
                    return ancestor
    return None


if __name__ == '__main__':
    for k in (2, 4, 8, 16, 32, 64):
        n = family(k)
        target = n
        for i in range(k+3):
            ancestor = two_run_ancestor(n, target)
            if ancestor is not None:
                break
            target = step(target)
        assert ancestor is not None
        assert i == (0 if k == 2 else k+2)
        print(k, i, ancestor, target)
