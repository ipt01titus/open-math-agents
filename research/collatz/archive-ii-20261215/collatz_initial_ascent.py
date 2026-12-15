"""Certificate for the minimum number of odd shortcut steps to T**i(n)
from a positive start below n, for every i in the initial odd run.
Here n=1+3**43*u and u is even, positive, with 4**43*u=-2 modulo 3**31.
Python 3.8+ without -O. No third-party dependencies.
"""
from collatz_74 import H, LIMIT, D, u0, n0, step, exclude, upper_bound

def lower_bound_ascent():
    # Assume at most 73+i odd branches on the reverse path. The first i
    # reverse steps contain d doublings, so cancel i-d odd branches.
    # Run them also on the virtual starting value 2*(3/2)**i-1.
    # Their virtual endpoint r is integral (difference from real = 3**d*D*u).
    # In z=x+1, the odd inverse multiplies by 2/3 and doubling maps z to 2*z-1.
    # Moving doublings to the end minimizes r, giving the interval below.
    #
    # Next cut after H+d additional odd inverses. Up to the cut each virtual
    # value after r stays positive integral. A path ending before the cut
    # cannot get below n: its slope A in n-1 has virtual value w+1 <= 2*A
    # and w >= 1. A path ending before i reverse steps cannot beat the path
    # consisting entirely of odd inverses, which returns to n after i steps.
    #
    # At the cut the real value is w+2**t*u, with t the number of steps
    # after r. Forward from w we must hit r in t steps with H+d odd branches.
    # Any continuation with <=LIMIT odd inverses has final value plus one
    # >= (w+2**t*u+1)*(2/3)**LIMIT. A smaller start requires 2**t < bound
    # below, using n/u <= n0/u0. Also w+1 <= 2*2**t/D.
    power_bound = (n0 * 3**LIMIT - 1) // (u0 * 2**LIMIT)
    max_time = power_bound.bit_length() - 1
    max_w = (2 * power_bound) // D - 1
    intervals = [(2*3**d - 2**d, 2*3**d) for d in range(max_time-H+1)]
    roots = nodes = 0
    for w in range(1, max_w+1):
        x, odd = w, 0
        for t in range(1, max_time+1):
            odd += x % 2
            x = step(x)
            if odd < H:
                continue
            low, high = intervals[odd-H]
            if low <= x < high:
                roots += 1
                nodes += exclude(w + 2**t*u0, 2**t, 1, LIMIT)
    return max_w, max_time, roots, nodes

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate checks")
    upper_bound()
    result = lower_bound_ascent()
    assert result == (383501, 85, 26617, 223098)
    print("Maximum w, maximum t, roots, nodes:", result)
