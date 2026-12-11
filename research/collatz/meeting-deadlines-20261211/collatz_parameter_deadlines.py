"""Within-progression descent for N(t)=27648*t-10. Run with Python 3 and NumPy.

T halves even integers and sends odd x to (3x+1)/2. A certificate means
T^i(N(t))=T^j(N(u)) for a positive u<t. The base N(1) reaches 1. This
file checks 44,684 entire classes modulo 147,456 for i,j<=25. Independently
it gives a lower bound on the fraction certified WITHIN EACH of the 147,456
classes with i<=658 and j<=57. It counts whole arithmetic progressions,
with no assumption of independence along a single infinite orbit.
No result here proves descent for every t or universal convergence.
"""
from collections import defaultdict
from fractions import Fraction
import numpy as np

M = 19683
Q = 147456


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def check_prefix():
    first, stride = 27648-10, 27648
    for _ in range(10):
        assert stride % 2 == 0
        stride = stride*(3 if first % 2 else 1)//2
        first = step(first)
    assert (first, stride) == (M-5, M)
    n = 27648-10
    for _ in range(45):
        n = step(n)
    assert n == 1


def target_words(depth):
    # For parameter s+2^j*l, the endpoint after the 10 common steps
    # and j specified steps is z+M*3^b*l. Index all binary parity words.
    tables = [defaultdict(list) for _ in range(depth+1)]
    for s in range(1, (1 << depth)+1):
        z, b = M*s-5, 0
        for j in range(depth+1):
            if s <= 1 << j:
                tables[b][z % (M*3**b)].append((j, s, z))
            b += z % 2
            z = step(z)
    return tables


def find_meeting(t, increment, depth, tables):
    y, stride = M*t-5, M*increment
    for i in range(depth+1):
        for b, table in enumerate(tables):
            base = M*3**b
            if stride % base:
                break
            for j, s, z in table.get(y % base, ()):
                u = s + (1 << j)*((y-z)//base)
                growth = (1 << j)*(stride//base)
                if 0 < u < t and growth <= increment:
                    return True
        if i < depth:
            assert stride % 2 == 0
            stride = stride*(3 if y % 2 else 1)//2
            y = step(y)
    return False


def short_classes(depth):
    tables = target_words(depth)
    parts = 1 << (depth-14)
    return {r for r in range(1, Q+1)
            if all(find_meeting(r+j*Q, parts*Q, depth, tables)
                   for j in range(parts))}


def ancestor_cost():
    # Let y=M*s-5. Given z=T^d(y), h odd steps imply
    # y<=2^d*z/3^h. Since N(s)=(1024*y-2170)/729, we get
    # N(s)<2^e*z for e=d+10-floor(log2(3^(6+h))).
    # At h odd steps a residue represents ALL its positive members mod
    # M*3^h: each permitted inverse step is positive and integral there.
    # Record the earliest d<=47 reaching each residue with exactly h odds.
    layers = [np.full(M*3**h, 255, dtype=np.uint8) for h in range(8)]
    layers[0][-5] = 0
    for d in range(1, 48):
        for h in reversed(range(len(layers))):
            old = layers[h]
            middle = (len(old)+1)//2
            new = old.copy()
            # Halving modulo an odd modulus sends even representatives to
            # the lower half and odd representatives to the upper half.
            np.minimum(new[:middle], np.maximum(old[::2], d), out=new[:middle])
            np.minimum(new[middle:], np.maximum(old[1::2], d), out=new[middle:])
            if h:
                # Odd branch from x mod q gives (3x+1)/2 mod 3q.
                prev = layers[h-1]
                for dest, source in ((new[2:middle:3], prev[1::2]),
                                     (new[middle::3], prev[::2])):
                    np.minimum(dest, np.maximum(source, d), out=dest)
            layers[h] = new

    cost = None
    for h, layer in enumerate(layers):
        shift = 10 - (3**(6+h)).bit_length() + 1
        exponent = layer.astype(np.int16) + shift
        cost = exponent if cost is None else np.minimum(exponent, np.tile(cost, 3))
    assert max(cost[1::3].max(), cost[2::3].max()) == 40
    # Only unit entries are used below. Their even and odd successors
    # are units. Clamp unused sentinel entries to fit signed bytes.
    cost = np.minimum(cost, 90).astype(np.int8)
    q = len(cost)
    middle = (q+1)//2
    for _ in range(8):
        # May stop now or advance one step from z before taking an
        # ancestor. A halving costs -1 bit, an odd step costs at most +1.
        # Both parities occur among positive numbers in each ternary class.
        # For residue 2i the odd branch is middle+3i mod q; for 2i+1
        # it is 2+3i. Both index sequences repeat after q/3 entries.
        odd0 = np.resize(np.roll(cost[2::3], -((middle-2)//3)), middle)
        odd1 = np.resize(cost[2::3], q//2)
        nxt = cost.copy()
        nxt[::2] = np.minimum(cost[::2], np.maximum(cost[:middle]-1, odd0+1))
        nxt[1::2] = np.minimum(cost[1::2], np.maximum(cost[middle:]-1, odd1+1))
        cost = nxt
    bound = int(max(cost[1::3].max(), cost[2::3].max()))
    assert bound == 32
    # For every unit z, there is s>=1 with N(s)<2^32*z and
    # T^i(z)=T^j(N(s)) for i<=8 and j<=57.
    return bound


def deadline_fraction(F, exponent):
    # Within one original class the first 14 parities of y=M*t-5 are fixed.
    # Each possible extension through F corresponds to exactly one binary
    # lift. This follows inductively: after i prescribed parities the
    # endpoint as the parameter increases through successive binary lifts
    # has odd stride, so precisely one of the next two lifts gives each bit.
    # Start with all 14 odd to obtain an upper bound on the missed fraction.
    counts = {14: 1}
    for i in range(15, F+1):
        nxt = defaultdict(int)
        for h, count in counts.items():
            for new_h in (h, h+1):
                if (3**new_h << (exponent+1)) > (1 << i):
                    nxt[new_h] += count
        counts = nxt

    # At the first crossing lambda_i=3^h/2^i <= 2^(-exponent-1),
    # T^i(y) = lambda_i*y + sum of lambda_i/(2*lambda_l) over odd
    # steps l (indexed by their completion time). Every such ratio is
    # <=1/2 by first crossing. Hence T^i(y)<=lambda_i*y + F/2.
    # If y>F*2^exponent this is <y/2^exponent. The ancestor bound
    # now gives N(u)<y<N(t), so u<t. The clocks are <=10+F+8 and <=57.
    # Discard every lifted class whose least t might violate this lower
    # bound on y. All its other members are discarded as well.
    small_t = ((F << exponent)+5)//M
    small_lifts = 1 + small_t//Q
    number_of_lifts = 1 << (F-14)
    return 1 - Fraction(sum(counts.values())+small_lifts, number_of_lifts)


if __name__ == "__main__":
    check_prefix()
    old, new = short_classes(14), short_classes(15)
    assert old < new and (len(old), len(new)) == (44510, 44684)
    print("Newly certified whole classes:", sorted(new-old))
    print("Whole classes remaining:", Q-len(new))
    exponent = ancestor_cost()
    for F in (256, 384, 512, 640):
        fraction = deadline_fraction(F, exponent)
        print(f"Clocks {F+18} and 57: lower coverage bound "
              f"{float(100*fraction):.10f}% (rounded) per original class.")
    assert deadline_fraction(640, exponent) > Fraction(999998, 1000000)
