"""Generate one requested bit of a parity-padded width-three instance on demand."""
from math import isqrt
from random import Random

from scan_conditional_marginals import mask_pair
from scan_permutation_text import serialized


def size(m):
    width = max(1, m.bit_length())
    return 2*width + 1 + 2*m*(width + 12)


def padded_bit(h, length, offset, read):
    """read(i) returns one binary digit of the original explicit description."""
    if h < 1 or length < 1:
        raise ValueError("the core and both parity blocks must be nonempty")
    m = h + 2*length
    w = m.bit_length()
    if not 0 <= offset < size(m):
        raise IndexError(offset)
    if offset < w:
        return 1
    if offset == w:
        return 0
    if offset < 2*w+1:
        return (m >> (2*w-offset)) & 1
    slot, field = divmod(offset - 2*w - 1, w + 12)
    side, row = divmod(slot, m)
    if row < h:
        old_w = h.bit_length()
        if field < w - old_w:
            return 0
        old_slot = side*h + row
        return read(2*old_w + 1 + old_slot*(old_w+12) + field - (w-old_w))

    block, j = divmod(row-h, length)
    address = h + (side ^ block)*length + j
    if field < w:
        return (address >> (w-1-field)) & 1
    column, low = divmod(field-w, 2)
    bit, q = divmod(column, 3)
    begin, finish = (((0, 1, 1), (0, 2, 2)) if block == 0 else
                     ((0, 2, 2), (0, 1, 1)))
    state = begin[q] if j == 0 else q
    if state < 2:
        state ^= bit
    if j + 1 == length:
        state = finish[state]
    return (state >> (1-low)) & 1


def verify():
    rng = Random(95473)
    checked = 0
    for h in (1, 2, 3, 5, 8, 15, 16, 23):
        pair = []
        for _ in range(2):
            order = list(range(h))
            rng.shuffle(order)
            pair.append([(i, tuple(tuple(rng.randrange(3) for _ in range(3)) for _ in (0, 1)))
                         for i in order])
        core = serialized(pair)
        for length in {1, 2, 3, h*(1+isqrt(h-1)), h*h.bit_length()}:
            expected = serialized(mask_pair(*pair, length))
            assert len(expected) == size(h+2*length)
            for i, wanted in enumerate(expected):
                calls = []
                def read(j):
                    calls.append(j)
                    return int(core[j])
                assert padded_bit(h, length, i, read) == int(wanted)
                assert len(calls) <= 1
            checked += len(expected)
    return checked


if __name__ == "__main__":
    print(f"Verified {verify()} output bits against materialized scanner pairs.")
