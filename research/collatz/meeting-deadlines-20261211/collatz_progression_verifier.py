"""Finite certificates for the progression N(t)=27648*t-10, t>=1.

Run with Python 3 and NumPy. T(x) is x/2 on even x and (3x+1)/2 on
odd x. Part 1 proves that every positive n coprime to 3 has an ancestor
N(t) within 57 steps (within 53 if n=17 mod 27). Part 2 proves descent
to a smaller positive parameter for 44,510 classes modulo 147,456.
The other 102,946 classes are left open by this test.

Sufficiency of every nonconstant arithmetic progression was proved by
K. G. Monks, "The sufficiency of arithmetic progressions for the 3x+1
conjecture" (2006). The bounds and finite descent checks below address
this particular progression. No Lean proof of Collatz is claimed.

If all N(t) converge, so does every unit by Part 1. Every positive
multiple of 3 reaches a unit by halving until odd and taking one odd
step. Thus it suffices to show, for each t>1, that N(t) shares a
trajectory with N(u) for some 1<=u<t. The base N(1) reaches 1. The
ancestor found in Part 1 need not be smaller than n.
"""
from collections import defaultdict
import numpy as np

START_MODULUS = 27648
IMAGE_MODULUS = 19683


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def check_initial_map():
    # An affine family with even stride has uniform next parity.
    value, stride = START_MODULUS-10, START_MODULUS
    for _ in range(10):
        assert stride % 2 == 0
        stride = stride*(3 if value % 2 else 1)//2
        value = step(value)
    assert (value, stride) == (IMAGE_MODULUS-5, IMAGE_MODULUS)
    value = START_MODULUS-10
    for _ in range(45):
        value = step(value)
    assert value == 1


def routing_bounds():
    # At exact odd count h, one bit represents an ENTIRE progression
    # modulo IMAGE_MODULUS*3^h. Initially T^10(N(t)) = 19683*t-5.
    levels = [np.zeros(IMAGE_MODULUS*3**h, dtype=bool) for h in range(8)]
    levels[0][-5] = True
    bounds = {}
    for depth in range(1, 48):
        for h in reversed(range(len(levels))):
            old = levels[h]
            modulus = len(old)
            middle = (modulus+1)//2
            # The halving branch sends residue x mod q to x/2 mod q.
            # Even residue representatives fill the lower half, odd ones
            # fill the upper half (division is modular).
            new = np.concatenate((old[::2], old[1::2]))
            new |= old
            if h:
                # Odd branch from x mod q/3 gives (3x+1)/2 mod q.
                # Odd x representatives fill 2,5,... in the lower half.
                # Even x representatives require adding q before halving.
                previous = levels[h-1]
                new[2:middle:3] |= previous[1::2]
                new[middle::3] |= previous[::2]
            levels[h] = new

        # Lift the progressions to a common modulus before taking unions.
        union = levels[0]
        for layer in levels[1:]:
            union = layer | np.tile(union, 3)
        if union[17::27].all():
            bounds.setdefault("17 mod 27", 10+depth)
        if union[1::3].all() and union[2::3].all():
            bounds.setdefault("all units", 10+depth)

    # Exactness over positive integers follows by reversing the word:
    # even inverse is 2x; odd inverse (2x-1)/3 is a positive odd integer
    # on the indicated class. No small representatives are lost.
    assert bounds == {"17 mod 27": 53, "all units": 57}
    return bounds


def parameter_descent():
    depth = 14
    binary = 1 << depth
    modulus = 9*binary
    M = IMAGE_MODULUS
    # For target parameter s+2^j*l, its j-step endpoint is exactly
    # z + M*3^b*l. Store one representative of every j-step parity word.
    targets = [defaultdict(list) for _ in range(depth+1)]
    for s in range(1, binary+1):
        z, b = M*s-5, 0
        for j in range(depth+1):
            if s <= 1 << j:
                targets[b][z % (M*3**b)].append((j, s, z))
            b += z % 2
            z = step(z)

    def descends(t):
        y, a = M*t-5, 0
        for i in range(depth+1):
            # For t+modulus*k, y increases by M*3^a*modulus/2^i.
            # Thus all compared endpoints retain their residue mod M*3^b
            # for b<=a+2. The target parameter is affine in k.
            for b in range(min(depth, a+2)+1):
                stride = M*3**b
                for j, s, z in targets[b].get(y % stride, ()):
                    u = s + (1 << j)*((y-z)//stride)
                    if 0 < u < t and (1 << j)*3**a <= (1 << i)*3**b:
                        # Positive slope and the slope comparison extend
                        # positivity and strict descent to every k>=0.
                        return True
            a += y % 2
            y = step(y)
        return False

    count = sum(descends(t) for t in range(1, modulus+1))
    assert (count, modulus-count) == (44510, 102946)
    return count, modulus


if __name__ == "__main__":
    check_initial_map()
    print("Maximum verified ancestor times:", routing_bounds())
    covered, total = parameter_descent()
    print(f"Strict within-progression descent: {covered}/{total} classes.")
