"""Exact immunity gaps: padding at a chosen length and verified search over gap guesses."""
from scan_conditional_marginals import mask_pair
from scan_permutation_text import runs

IDENTITY = ((0, 1, 2), (0, 1, 2))


def pad_at_gap(first, second, m, d):
    """Realize exactly d, preserving the old common-word decision and word projection."""
    h = len(first)
    if len(second) != h or not h+1 <= d <= m-1 or (m-d+1) % 2:
        raise ValueError("require equal cores, h+1 <= d <= m-1 and d == m-1 mod 2")
    ignored = [(i, IDENTITY) for i in range(h, d-1)]
    return mask_pair(list(first) + ignored, list(second) + ignored, (m-d+1)//2)


def clamp_gap(m, cap):
    """Largest nonnegative feasible parity at most cap, or None if none exists."""
    d = min(cap, m-1)
    d -= (m-1-d) % 2
    return d if d >= 0 else None


def select_length(h, cap):
    """For an evaluable envelope growing faster than log, the first exponent is o(h)."""
    e = 1
    while True:
        m = h + (1 << e)
        if cap(m) >= h+1:
            return m, e
        e += 1


def override(rows, pins, word):
    """Force original bits, keeping explicit rows and their original physical coordinates."""
    out = []
    for i, cols in rows:
        if pins >> i & 1:
            fixed = cols[word >> i & 1]
            cols = (fixed, fixed)
        out.append((i, cols))
    return out


def verified_shell_search(first, second, m, decide):
    """Try every attainable gap. decide is the clocked decision procedure in the theorem.

    Given one always-correct guessed shell at length m, this returns a verified
    original common word on every YES instance and None on every NO instance.
    Calls on other guesses may give arbitrary Boolean answers.
    """
    h = len(first)
    if len(second) != h or m < h+2:
        raise ValueError("requested length has no space for the core and two positive pads")
    start = h+1 + ((m-h) % 2)
    for d in range(start, m, 2):
        word = 0
        for i in range(h):
            pins = (1 << (i+1))-1
            a, b = pad_at_gap(override(first, pins, word), override(second, pins, word), m, d)
            if not decide(a, b):
                word |= 1 << i
        if runs(first, word) and runs(second, word):
            return word
    return None


def equality_pair(m, d):
    """An equality core of k=floor((d-1)/2) pairs, plus up to one ignored core bit."""
    h = d-1
    if h < 0:
        raise ValueError("require d >= 1")
    k = h//2
    first = []
    for i in range(k):
        # States 0/1 remember the left bit; state 2 is an absorbing failed comparison.
        first.append((i, ((0,0,2), (1,1,2))))
        first.append((k+i, ((0,2,2), (2,0,2))))
    if h % 2:
        first.append((2*k, IDENTITY))
    second = [(i, IDENTITY) for i in reversed(range(h))]
    return pad_at_gap(first, second, m, d)
