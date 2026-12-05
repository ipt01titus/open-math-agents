"""Explicit scan descriptions for routed equality, inequality and binary inner product.

Each side supplies (label, bit-iterator) blocks, once per label, in any order.
All modes start in state zero and have the sole accepting state zero.
"""

from contextlib import ExitStack
from itertools import chain, islice
from math import isqrt
from tempfile import TemporaryFile

EQ, NE, IP, THREE = "equal", "unequal", "inner", "three-live-inner"
ID = (0, 1, 2)
TO_ONE = (1, 1, 2)
FLIP = (1, 0, 2)
SELECT = (ID, (2, 2, 2))


def payload(mode, side, bit, sign, last):
    if mode == EQ or (mode in (IP, THREE) and side == 0):
        pair = (ID, TO_ONE) if bit == 0 else (TO_ONE, ID)
    elif mode in (IP, THREE):
        pair = (ID, FLIP if bit else ID)
    elif mode == NE:
        pair = (ID, TO_ONE if sign == bit else ID)
    else:
        raise ValueError(mode)
    complement = (mode == IP and side == 1) or (mode == NE and side == 0)
    if last and complement:
        return tuple(tuple(2 if s == 2 else 1 - s for s in col) for col in pair)
    return pair


def guard(side, which):
    if which == "s":
        return SELECT
    if which == "p":
        return (ID, TO_ONE) if side == 0 else (ID, FLIP)
    if which == "z":
        return ((0, 1, 1), (1, 1, 0)) if side == 0 else (FLIP, ID)
    raise ValueError(which)


def row_count(mode, m, b):
    if mode not in (EQ, NE, IP, THREE) or min(m, b) < 1:
        raise ValueError("use a supported mode and nonempty blocks")
    return m * b * (2 if mode == NE else 1) + (3 if mode == THREE else 0)


def generate(mode, side, m, b, records):
    """Emit one table with one pass over its fixed-shape source."""
    count = row_count(mode, m, b)
    width = 2 if mode == NE else 1
    start = 2 if mode == THREE else 0
    if mode == THREE:
        yield 0, guard(side, "s")
        yield 1, guard(side, "p")
    emitted = 0
    for label, bits in records:
        if not 0 <= label < m:
            raise ValueError("bad block label")
        length = 0
        for bit in bits:
            if bit not in (0, 1) or length >= b:
                raise ValueError("bad record payload")
            for sign in range(width):
                addr = start + (label * b + length) * width + sign
                emitted += 1
                yield addr, payload(mode, side, bit, sign, emitted == count)
            length += 1
        if length != b:
            raise ValueError("truncated record")
    if emitted != width * m * b:
        raise ValueError("wrong number of rows")
    if mode == THREE:
        yield count - 1, guard(side, "z")


def encode(mode, m, b, left, right):
    count = row_count(mode, m, b)
    w = count.bit_length()
    yield "1" * w + "0" + format(count, f"0{w}b")
    for side, records in enumerate((left, right)):
        for addr, cols in generate(mode, side, m, b, records):
            yield format(addr, f"0{w}b") + "".join(format(q, "02b") for col in cols for q in col)


def routed_inner(m, b, source, mode=THREE):
    """Convert 2*m*b source bits, physically ordered x then y, in one forward scan."""
    u = isqrt(m)
    if u * u != m or mode not in (IP, THREE):
        raise ValueError("inner product needs a square number of blocks for this routing")
    stream = iter(source)

    def tagged(side):
        for i in range(m):
            label = (u - 1 - i // u) * u + i % u if side == 0 else i
            yield label, islice(stream, b)

    yield from encode(mode, m, b, tagged(0), tagged(1))
    if next(stream, None) is not None:
        raise ValueError("trailing source bits")


def decode(mode, m, b, chunks):
    """Extract side, canonical payload address and bit in physical order, on the promise."""
    stream = chain.from_iterable(chunks)
    count = row_count(mode, m, b)
    w = count.bit_length()
    start = 2 if mode == THREE else 0

    def take(n):
        chars = "".join(islice(stream, n))
        if len(chars) != n:
            raise ValueError("truncated description")
        return chars

    if take(2 * w + 1) != "1" * w + "0" + format(count, f"0{w}b"):
        raise ValueError("wrong scan header")
    for side in range(2):
        for row in range(count):
            addr = int(take(w), 2)
            fields = take(12)
            cols = tuple(tuple(int(fields[j:j + 2], 2) for j in range(i, i + 6, 2)) for i in (0, 6))
            if mode == THREE and row in (0, 1, count - 1):
                name = "s" if row == 0 else "p" if row == 1 else "z"
                if addr != row or cols != guard(side, name):
                    raise ValueError("bad guard")
                continue
            sign = addr % 2 if mode == NE else 0
            c0 = payload(mode, side, 0, sign, row + 1 == count)
            c1 = payload(mode, side, 1, sign, row + 1 == count)
            if cols == c0:
                bit = 0
            elif cols == c1:
                bit = 1
            else:
                raise ValueError("outside the payload promise")
            if mode != NE or sign == 0:
                yield side, (addr - start) // (2 if mode == NE else 1), bit
    if next(stream, None) is not None:
        raise ValueError("trailing data")


def radix_external(src, dest, bins, m, b):
    """Stable binary partitions. Each seek(0) is a rewind of a sequential tape."""
    k = (m - 1).bit_length()
    for digit in reversed(range(k)):
        counts = [0, 0]
        src.seek(0)
        for out in bins:
            out.seek(0)
        for _ in range(m):
            label = src.read(k)
            selected = label[digit] - ord("0")
            out = bins[selected]
            out.write(label)
            for _ in range(b):
                out.write(src.read(1))
            counts[selected] += 1
        dest.seek(0)
        for group, amount in zip(bins, counts):
            group.seek(0)
            for _ in range(amount):
                for _ in range(k + b):
                    dest.write(group.read(1))
        src, dest = dest, src
    src.seek(0)
    return src


def exact(mode, m, b, chunks):
    """Dense records live on external files. Only one label at a time is held internally."""
    k = (m - 1).bit_length()
    with ExitStack() as stack:
        def tape():
            return stack.enter_context(TemporaryFile())

        original = [tape(), tape()]
        for side, addr, bit in decode(mode, m, b, chunks):
            label, offset = divmod(addr, b)
            if offset == 0 and k:
                original[side].write(format(label, f"0{k}b").encode())
            original[side].write(bytes([ord("0") + bit]))
        bins = [tape(), tape()]
        left, right = [radix_external(f, tape(), bins, m, b) for f in original]
        different = False
        parity = False
        for _ in range(m):
            if left.read(k) != right.read(k):
                raise ValueError("unmatched labels")
            for _ in range(b):
                x, y = left.read(1), right.read(1)
                different |= x != y
                parity ^= x == y == b"1"
        if mode in (IP, THREE):
            return parity
        return different if mode == NE else not different


def fingerprint_setup(length):
    domain = 1 << (4 * length - 1).bit_length()
    prime = domain + 1
    while any(prime % d == 0 for d in range(2, isqrt(prime) + 1)):
        prime += 1
    return domain, prime


def fingerprint(mode, m, b, chunks, seed):
    if mode not in (EQ, NE):
        raise ValueError("fingerprinting is for equality or its complement")
    domain, prime = fingerprint_setup(m * b)
    if not 0 <= seed < domain:
        raise ValueError("seed outside domain")
    value = 0
    for side, addr, bit in decode(mode, m, b, chunks):
        if bit:
            value = (value + (1 if side == 0 else -1) * pow(seed, addr, prime)) % prime
    return (value == 0) if mode == EQ else (value != 0)
