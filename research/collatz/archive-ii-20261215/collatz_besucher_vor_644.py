"""Finite witness check for ordinary Collatz steps C. Python 3, no dependencies.

For all n in the progression returned below, C^644(n)<n. For no m<n,
501<=i<644 and j<=LIMIT is C^j(m)=C^i(n). Changing LIMIT requests another test.
An inconclusive branch raises AssertionError; enable assertions.

The backwards state is z=x+b*t, t>=0, with b even. A legal reverse step
either doubles z or sends an even z congruent to 1 mod 3 to (z-1)/3.
From an odd z each division requires a preceding doubling, from an even z
the first division can be immediate. In z+1 coordinates a doubling followed
by division multiplies by 2/3. Deleting surplus doublings decreases the
result, even if the relaxed path becomes fractional. Thus, for r remaining
steps and e=int(z is even), every ancestor is at least
2^(d-e)*(z+1+e)/3^d - 1 when d=floor((r+e)/2)>0. More pairs only lower
the relaxed result. If d=0, only doublings or the empty path are possible.
The test compares both affine coefficients with n to cover the full class.
"""

LIMIT = 180


def progression():
    power = 2**383
    v = (2**240 - 3**240*138)*pow(19683*3**491, -1, power) % power
    return 27+4096*3**251*v, 4096*3**251*power


def verify(limit):
    seed, stride = progression()
    visited = 0
    powers = [3**d for d in range(limit+2)]

    def exclude(x, b, remaining):
        nonlocal visited
        visited += 1
        assert b % 2 == 0 and b % 3 == 0
        assert x >= seed and b >= stride
        even = int(x % 2 == 0)
        pairs = (remaining + even)//2
        if pairs == 0 or x % 3 == 0:
            return
        mul, den = 2**(pairs-even), powers[pairs]
        if mul*(x+1+even) >= (seed+1)*den and mul*b >= stride*den:
            return
        exclude(2*x, 2*b, remaining-1)
        if even and x % 3 == 1:
            exclude((x-1)//3, b//3, remaining-1)

    x, b = seed, stride
    previous_odd = None
    for i in range(644):
        assert x >= seed and b >= stride and b % 2 == 0 and b % 3 == 0
        # The actual preceding branch returns to target i-1 with one
        # fewer visitor step, so induction has already excluded it.
        if i < 501:
            pass
        elif i == 501:
            exclude(x,b,limit)
        elif previous_odd:
            exclude(2*x,2*b,limit-1)
        elif x % 2 == 0 and x % 3 == 1:
            exclude((x-1)//3,b//3,limit-1)
        previous_odd = bool(x % 2)
        if previous_odd:
            x,b = 3*x+1,3*b
        else:
            x,b = x//2,b//2
    assert 0 < x < seed and 0 < b < stride
    # Up to target 500 the prior proof in collatz_trefffrist_500_644.md
    # already excludes both clocks up to 500. For ANY earlier meeting,
    # shorten the visitor by starting at its last state below n. Reversing
    # this suffix, each division contributes at least (1-1/n)/3 and each
    # doubling exactly 2. Hence 2^e < (3*n/(n-1))^a, where a counts
    # divisions and e doublings. For a<=70 the suffix has length <=180.
    assert seed >= 32768 and (3*32768)**70 < 2**111 * 32767**70
    return visited


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    nodes = verify(LIMIT)
    assert nodes == 74323154
    print('All branches verified:', nodes)
