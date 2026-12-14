"""Compare the online algorithm with all masks and all polynomials up to four variables."""
from itertools import combinations


def stream(word, r, budget):
    active, terms, peak = 0, set(), 0
    for i in range(1 << r):
        bit = (word >> i) & 1
        if bit:
            new = i & ~active
            while new:
                a = new & -new
                active |= a
                new ^= a
                copies = {t | a for t in terms if (t | a) < i}
                assert terms.isdisjoint(copies)
                terms.update(copies)
                if len(terms) > budget:
                    return None
        if not i & ~active and bit != sum(t & i == t for t in terms) % 2:
            terms.add(i)
        if len(terms) > budget:
            return None
        assert len(terms) >= peak
        peak = len(terms)
    return active, frozenset(terms)


def direct(r):
    """Enumerate descriptions, independently of streaming and inversion."""
    representations = {}
    count = 0
    for mask in range(1 << r):
        allowed = [j for j in range(1 << r) if j & ~mask == 0]
        basis = {j: sum(1 << i for i in allowed if j & i == j) for j in allowed}
        for k in range(len(allowed)+1):
            for terms in combinations(allowed, k):
                word = 0
                for j in terms:
                    word ^= basis[j]
                representations.setdefault(word, []).append((mask, frozenset(terms)))
                count += 1
    assert len(representations) == 1 << (1 << r)
    for word, choices in representations.items():
        mask, terms = stream(word, r, 1 << r)
        assert (mask, terms) in choices
        assert all(mask & ~m == 0 and terms <= p for m,p in choices)
        assert stream(word, r, len(terms)) == (mask, terms)
        if terms:
            assert stream(word, r, len(terms)-1) is None
    return len(representations), count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without optimization')
    tests = [direct(r) for r in range(5)]
    print('Words and descriptions checked', sum(t[0] for t in tests), sum(t[1] for t in tests))
