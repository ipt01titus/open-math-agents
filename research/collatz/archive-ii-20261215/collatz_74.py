"""Finite certificate for direct hits on n = 1 + 3**43*u.
u ranges over positive even integers with 4**43*u = -2 modulo 3**31.
Run with ordinary Python 3, without -O (the certificate uses assertions).
"""
H = 43
LIMIT = 30
D = 3**H
MOD = 3**31
u0 = (-2 * pow(4**H, -1, MOD)) % MOD
if u0 % 2:
    u0 += MOD
n0 = 1 + D * u0

def step(x):
    return (3*x + 1)//2 if x % 2 else x//2

def exclude(x, numerator, denominator, remaining):
    """x is the value at u0, numerator/denominator the slope in u.
    Residues on the progression agree for every remaining inverse odd branch.
    Both inequalities below are tested at u0 and in the slope.
    """
    assert x >= n0 and numerator >= D * denominator
    factor = 2**remaining
    divisor = 3**remaining
    if ((x + 1)*factor >= (n0 + 1)*divisor
            and numerator*factor >= D*denominator*divisor):
        return 1
    nodes = 1
    if remaining and x % 3 == 2:
        nodes += exclude((2*x - 1)//3, 2*numerator, 3*denominator, remaining - 1)
    return nodes + exclude(2*x, 2*numerator, denominator, remaining)

def lower_bound():
    # A reverse path with <= H odd branches lifts the same path from 1,
    # whose endpoint w is >=1 and <= its slope. It cannot reach below n.
    # Otherwise cut immediately after reverse odd branch H.
    # The cut is w + 2**t*u, where T**t(w)=1 with exactly H odd steps.
    # The remaining <= LIMIT odd branches shrink x+1 by at most (2/3)**LIMIT.
    # Since w <= 2**t/3**H, the cut is at least w*n.
    # A final integer m<n requires (w*n+1)*(2/3)**LIMIT <= m+1 <= n.
    # The following slightly larger bound uses n/(n-1) <= n0/(n0-1).
    max_w = (n0 * 3**LIMIT - 1)//((n0-1)*2**LIMIT)
    roots = nodes = 0
    for w in range(1, max_w + 1):
        x, t, odd = w, 0, 0
        while x != 1 and odd <= H:
            odd += x % 2
            x = step(x)
            t += 1
        if odd <= H:
            # At 1, each further 1 -> 2 -> 1 cycle adds one odd step.
            t += 2*(H - odd)
            roots += 1
            nodes += exclude(w + 2**t*u0, 2**t, 1, LIMIT)
    return max_w, roots, nodes

def upper_bound():
    # For every permitted u, m+1 = 2**31 * (2+4**H*u)/MOD.
    # The strict slope inequality and the test at u0 give m<n on the progression.
    # After 31 odd steps the witness is 1+4**43*u.
    # Each subsequent odd/even pair replaces 1+4*z by 1+3*z.
    assert (2 + 4**H*u0) % MOD == 0
    assert 2**31 * 4**H < MOD * D
    m = 2**31 * ((2 + 4**H*u0)//MOD) - 1
    assert 0 < m < n0
    x, odd = m, 0
    for _ in range(31 + 2*H):
        odd += x % 2
        x = step(x)
    assert (x, odd) == (n0, 74)

if __name__ == '__main__':
    upper_bound()
    counts = lower_bound()
    assert counts == (191751, 117799, 176131)
    print("Minimum odd steps: 74. Reference seeds, roots, search nodes:", counts)
