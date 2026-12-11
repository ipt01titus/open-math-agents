"""Find a binary progression on which x and x-d meet at the same time.

Run directly for the examples. The lift(d,b,r) API returns (s,R), meaning
every x>d congruent to R modulo 2**s works, and R == r modulo 2**b.
All arithmetic is integral. See collatz_prescribed_gap.md for the bound.
"""


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def prefix(x, steps):
    odds = 0
    for _ in range(steps):
        odds += x % 2
        x = step(x)
    return x, odds


def lift(d, b=0, r=0):
    if d < 1 or b < 0:
        raise ValueError("d must be positive and b nonnegative")
    s = b
    r %= 2**b
    # Values for x=r; on x=r+2**s*j their strides are 3**counts[i].
    paths = [prefix(r, b), prefix(r-d, b)]
    values = [value for value, count in paths]
    counts = [count for value, count in paths]

    def append(track, parity):
        nonlocal s, r
        bit = (parity-values[track]) % 2
        r += bit << s
        s += 1
        for i in range(2):
            z = values[i] + bit * 3**counts[i]
            counts[i] += z % 2
            values[i] = step(z)

    while counts[0] != counts[1]:
        low = int(counts[0] > counts[1])
        high = 1-low
        ratio = 3**(counts[high]-counts[low])
        offset = values[high] - ratio*values[low]
        divisor = (ratio-1) & -(ratio-1)
        if offset % 2:
            append(low, 1)
        elif offset % (2*divisor) == 0:
            append(low, 1)
        else:
            append(low, 0)

    while values[0] != values[1]:
        large = int(values[1] > values[0])
        distance = values[large]-values[1-large]
        if distance % 2 == 0:
            append(large, 0)
            continue
        # Both words have one odd step, at the positions p and q.
        positions = next((p, q) for p in range(3) for q in range(3)
                         if (3*distance+2**p-2**q) % 8 == 0)
        for i in range(3):
            append(large, int(i == positions[0]))
    assert counts[0] == counts[1]
    assert s <= 11*b + 3*d.bit_length() + 7
    return s, r


def parameter_lift(d, b, r):
    modulus = 3**9
    s, residue = lift(modulus*d, b, modulus*r-5)
    return 10+s, (residue+5)*pow(modulus, -1, 2**s) % 2**s


if __name__ == '__main__':
    for d in range(1, 65):
        for b in range(6):
            for r in range(2**b):
                s, residue = lift(d,b,r)
                assert residue % 2**b == r
                for j in (d+1, d+2):
                    x = residue + (j << s)
                    assert prefix(x,s) == prefix(x-d,s)

    for b,r in [(14,9004), (437,4*pow(3**9,-1,2**437))]:
        time, residue = parameter_lift(1,b,r)
        t = residue + (1 << (time-10))
        assert prefix(27648*t-10,time) == prefix(27648*(t-1)-10,time)
        print("prescribed bits, meeting time, parameter residue:",b,time,residue)


def verify_earliest_adjacent():
    from itertools import combinations

    modulus = 19683
    for s in (18, 19):
        classes = []
        for h in range(s+1):
            if 2**(s-h) <= modulus:
                break
            numerators = set()
            for positions in combinations(range(s), h):
                numerator = 0
                for p in positions:
                    numerator = 3*numerator+2**p
                numerators.add(numerator)
            for numerator in numerators:
                if numerator+modulus*3**h in numerators:
                    y = -numerator*pow(3,-h,2**s)
                    classes.append((y+5)*pow(modulus,-1,2**s) % 2**s)
        assert classes == ([171000] if s == 19 else [])
        for t in range(2, 1+(3*modulus+2**s+10)//(2*modulus)):
            assert prefix(modulus*t-5,s)[0] != prefix(modulus*(t-1)-5,s)[0]
    assert prefix(27648*171000-10,29) == prefix(27648*170999-10,29) == (173333,9)


if __name__ == '__main__':
    verify_earliest_adjacent()
