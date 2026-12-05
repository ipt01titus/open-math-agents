"""Fixed-width row descriptions giving exact permutation inequality."""

from itertools import chain

FIRST = ((0, 0, 2), (1, 1, 2))
LAST = ((0, 2, 2), (2, 0, 2))
SWAP_LAST = tuple(tuple({0: 2, 2: 0, 1: 1}[s] for s in col) for col in LAST)


def table(p, complement=False):
    m = len(p)
    if not m or sorted(p) != list(range(m)):
        raise ValueError("nonempty permutation required")
    # The second half of a permutation of 2m labels is fixed pointwise.
    rows = []
    for i, j in enumerate(chain(p, range(m, 2 * m))):
        rows.append((i, FIRST))
        cols = SWAP_LAST if complement and i == 2 * m - 1 else LAST
        rows.append((2 * m + j, cols))
    return rows


def serialized(scans):
    m = len(scans[0])
    w = max(1, m.bit_length())
    if any(
        len(side) != m or sorted(j for j, _ in side) != list(range(m)) for side in scans
    ):
        raise ValueError("invalid row orders")
    return (
        "1" * w
        + "0"
        + format(m, f"0{w}b")
        + "".join(
            format(j, f"0{w}b") + "".join(format(s, "02b") for col in cols for s in col)
            for side in scans
            for j, cols in side
        )
    )


def cut_interval(m):
    """Boundary index is the number of input cells strictly on the left."""
    rows = 4 * m
    w = rows.bit_length()
    start = 2 * w + 1 + 2 * m * (w + 12)
    return range(start, start + 2 * m * (w + 12))


def runs(side, word):
    state = 0
    for i, cols in side:
        state = cols[(word >> i) & 1][state]
    return state == 0


def witness(p, q):
    """A accepts, B detects a differing matched edge."""
    i = next((i for i in range(len(p)) if p[i] != q[i]), None)
    return None if i is None else (1 << i) | (1 << (2 * len(p) + p[i]))


def compare_segments(text, left, right):
    """Repeated sweeps comparing two marked lengths on the input tape.

    The verifier visits the active cells from left to right with one parity bit
    per segment, retaining the second live cell of each pair. The list stores
    the tape tracks. It does not enter into the machine's finite control.
    """
    tracks = [
        1 if left[0] <= i < left[1] else 2 if right[0] <= i < right[1] else 0
        for i in range(len(text))
    ]
    passes = 0
    remaining = True
    while remaining:
        remaining = False
        parity = [0, 0, 0]
        for j, mark in enumerate(tracks):
            if mark:
                parity[mark] ^= 1
                if parity[mark]:
                    tracks[j] = 0
                else:
                    remaining = True
        passes += 1
        if parity[1] != parity[2]:
            return False, passes
    return True, passes


def verify_marks(text, header_end, middle, i, j):
    """Check a nondeterministic certificate for permutation inequality on the promise."""
    sep = text.find("0")
    if not (0 <= sep < header_end <= i < middle <= j < len(text)):
        return False
    if text[i] == text[j] or middle - i - 1 < 12 or len(text) - j - 1 < 12:
        return False
    pairs = [
        ((0, sep), (sep + 1, header_end)),
        ((header_end, middle), (middle, len(text))),
        ((header_end, i), (middle, j)),
    ]
    return all(compare_segments(text, a, b)[0] for a, b in pairs)
