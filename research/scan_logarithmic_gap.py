"""Exact intersection of quarter-density width-three scans in 2^O(d) poly(m).

Each term is a dyadic coefficient times a Walsh character on a subcube.
The key (pins, ones, parity) uses physical coordinates in all three masks.
"""
from fractions import Fraction

from scan_fixed_immunity_gap import quarter_immunity, suffix_parity, suffix_patterns
from scan_quadratic_joint import parity

UNIT = (0, 0, 0)


def terms_add(out, key, value):
    value += out.get(key, 0)
    if value:
        out[key] = value
    else:
        out.pop(key, None)


def times(left, right):
    """Canonical product of two unsigned cube-character keys; sign zero means disjoint."""
    p, v, s = left
    q, w, t = right
    if (v ^ w) & p & q:
        return UNIT, 0
    pins, ones, mask = p | q, v | w, s ^ t
    return (pins, ones, mask & ~pins), (-1 if parity(mask & ones) else 1)


def unary(i, zero, one):
    """One signed cube-character represents any one-bit map into {-1,0,1}."""
    bit = 1 << i
    if not zero:
        return (bit, bit, 0), one
    if not one:
        return (bit, 0, 0), zero
    return (0, 0, bit if one != zero else 0), zero


def patterns_by_layer(rows, terminal):
    layers = [None] * (len(rows) + 1)
    layers[-1] = {terminal}
    for j in reversed(range(len(rows))):
        _, cols = rows[j]
        layers[j] = {sum(1 << q for q, dest in enumerate(col) if mask >> dest & 1)
                     for col in cols for mask in layers[j + 1]}
    return layers


def sparse_spectrum(rows, terminal, width):
    """List the normalized nonzero coefficients with an exact zero-subtree test."""
    layers = patterns_by_layer(rows, terminal)
    active = [(0, 0, (1,) + (0,) * (width - 1))]
    scale = 1 << len(rows)
    output = {}
    while active:
        j, mask, vec = active.pop()
        # All ordinary suffix evaluations vanish iff all their Walsh coefficients vanish.
        if not any(sum(v for q, v in enumerate(vec) if states >> q & 1)
                   for states in layers[j]):
            continue
        if j == len(rows):
            weight = sum(v for q, v in enumerate(vec) if terminal >> q & 1)
            output[mask] = Fraction(weight, scale)
            continue
        coordinate, cols = rows[j]
        images = []
        for col in cols:
            image = [0] * width
            for q, dest in enumerate(col):
                image[dest] += vec[q]
            images.append(image)
        low, high = images
        active.append((j+1, mask, tuple(a+b for a,b in zip(low, high))))
        active.append((j+1, mask | (1 << coordinate), tuple(a-b for a,b in zip(low, high))))
    return output


def reached_by_layer(rows):
    reached = [1]
    for _, cols in rows:
        states = {dest for col in cols for q, dest in enumerate(col) if reached[-1] >> q & 1}
        reached.append(sum(1 << q for q in states))
    return reached


def observable_frames(prefix, live_mask, reached):
    """Use the all-zero continuation as a single probe at every layer."""
    frames = [None] * len(prefix)
    prefix_mask = sum(1 << i for i, _ in prefix)
    probe = live_mask
    for j in reversed(range(len(prefix))):
        i, cols = prefix[j]
        prefix_mask ^= 1 << i
        probe = sum(1 << q for q, dest in enumerate(cols[0]) if probe >> dest & 1)
        yes, no = reached[j] & probe, reached[j] & ~probe
        if yes and no:
            positive = yes & (yes - 1) == 0
            singleton = yes if positive else no
            observable = singleton.bit_length() - 1
        else:
            # The twisted live predicate restricted here is signed full parity
            # on j bits. Its degree bound implies j <= d.
            observable, positive = 0, None
        p, q = (v for v in range(3) if v != observable)
        frames[j] = observable, p, q, positive, prefix_mask
    return frames


def indicator_spectrum(prefix, j, frame, live_spectrum):
    s, _, _, positive, prefix_mask = frame
    if positive is None:
        return sparse_spectrum(prefix[:j], 1 << s, 3)
    # On the zero suffix a character simply drops the suffix coordinates.
    out = {} if positive else {0: 1}
    sign = 1 if positive else -1
    for mask, coeff in live_spectrum.items():
        terms_add(out, mask & prefix_mask, sign * coeff)
    return out


def affine_pullback(prefix, live_mask, target, reached, live_spectrum=None):
    """Indicator of target at the final prefix layer, as signed terms."""
    if live_spectrum is None:
        live_spectrum = sparse_spectrum(prefix, live_mask, 3)
    frames = observable_frames(prefix, live_mask, reached)
    out = {}
    tail, tail_sign = UNIT, 1
    next_target = target
    for j in reversed(range(len(prefix))):
        s, p, q, _, _ = frames[j]
        i, cols = prefix[j]
        v0, v1 = (tuple(int(dest == next_target) for dest in col) for col in cols)
        constant, sign = unary(i, v0[q], v1[q])
        if sign:
            key, extra = times(constant, tail)
            terms_add(out, key, tail_sign * sign * extra)
        obs, sign = unary(i, v0[s] - v0[q], v1[s] - v1[q])
        if sign:
            key, extra = times(obs, tail)
            factor = tail_sign * sign * extra
            for mask, coeff in indicator_spectrum(prefix, j, frames[j], live_spectrum).items():
                product_key, phase = times((0, 0, mask), key)
                terms_add(out, product_key, factor * phase * coeff)
        transfer, sign = unary(i, v0[p] - v0[q], v1[p] - v1[q])
        if not sign:
            return out
        tail, extra = times(transfer, tail)
        tail_sign *= sign * extra
        next_target = p
    if next_target == 0:
        terms_add(out, tail, tail_sign)
    return out


def scan_terms(scan, t=None):
    """Recognize the promise and compile one acceptance indicator."""
    order = quarter_immunity(scan)
    if order is None or (t is not None and not 0 <= t <= order):
        raise ValueError("scan must have quarter density and the requested immunity")
    if t is None:
        t = order
    n = len(scan) - t
    prefix, suffix = scan[:n], scan[n:]
    width = len(scan[0][1][0])
    reached = reached_by_layer(prefix)
    patterns = suffix_patterns(suffix, reached[-1])
    if len(patterns) == 1:
        return {(0, 0, mask): coeff for mask, coeff in
                sparse_spectrum(prefix, next(iter(patterns)), width).items()}

    if width != 3 or len(patterns) != 2 or any(mask == 0 or mask & (mask-1) for mask in patterns):
        raise ValueError("invalid quarter cut")
    first, other = sorted(patterns)
    live_mask = first | other
    target = first.bit_length() - 1
    suffix_mask, phase = suffix_parity(suffix, target)
    # S=2*accept_from_target-1 is +/- a suffix character.
    suffix_sign = 1 if phase else -1
    out = {}
    live_spectrum = sparse_spectrum(prefix, live_mask, width)
    for mask, coeff in live_spectrum.items():
        terms_add(out, (0, 0, mask), coeff / 2)
        terms_add(out, (0, 0, mask ^ suffix_mask), -suffix_sign * coeff / 2)
    for (pins, ones, mask), coeff in affine_pullback(prefix, live_mask, target, reached, live_spectrum).items():
        terms_add(out, (pins, ones, mask ^ suffix_mask), suffix_sign * coeff)
    return out


def joint_terms(first, second):
    out = {}
    for a, ca in first.items():
        for b, cb in second.items():
            key, sign = times(a, b)
            if sign:
                terms_add(out, key, sign * ca * cb)
    return out


def mass(terms, m, pins=0, ones=0):
    value = Fraction(0)
    for term, coeff in terms.items():
        (fixed, _, remaining), sign = times(term, (pins, ones, 0))
        if sign and not remaining:
            value += sign * coeff * (1 << (m - bin(fixed).count("1")))
    if value.denominator != 1 or value < 0:
        raise ValueError("expected a nonnegative integral count")
    return int(value)


def intersection(first, second, t=None):
    m = len(first)
    if m != len(second):
        raise ValueError("different scan lengths")
    both = joint_terms(scan_terms(first, t), scan_terms(second, t))
    count = mass(both, m)
    if not count:
        return 0, None
    word = 0
    for i in range(m):
        if not mass(both, m, (1 << (i+1))-1, word):
            word |= 1 << i
    return count, word
