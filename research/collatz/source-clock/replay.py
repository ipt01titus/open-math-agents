"""Independent integer checks for the source-clock bound and parity arguments."""
from collections import Counter

STRIDE = 2**85 * 3**63
ANCHOR_STRIDE = 3**116


def family(k):
    return 50815 + STRIDE * k


def anchor(k):
    return 25463 + ANCHOR_STRIDE * k


def ordinary(x):
    return x // 2 if x % 2 == 0 else 3 * x + 1


def shortcut(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def to_one(x):
    values = [x]
    while values[-1] != 1:
        if len(values) >= 5000:
            raise AssertionError("unexpected sample path")
        values.append(ordinary(values[-1]))
    return values


def check_sharp_bound():
    paths = [to_one(family(k)) for k in range(36)]
    target = set(paths[35])
    # Beyond the recorded path only the numbers 1, 2 and 4 recur.
    assert {1, 2, 4} <= target
    assert 16 == paths[35][1251] == paths[0][273]
    assert paths[0][272] == 5 and sum(x % 2 for x in paths[0][:273]) == 101
    assert all(5 in path for path in paths[1:35])
    for path in paths[:35]:
        # Search every eligible state. The formal proof independently checks
        # just the last eligible state and uses determinism to cover the prefix.
        departures = 0
        for i, x in enumerate(path):
            if i <= 272 or departures <= 100:
                assert x not in target
            departures += x % 2
    assert paths[1][138 + 1241] == paths[0][138 + 131] == 40
    assert 13 not in set(paths[1][138:]) and 80 not in set(paths[0][138:])
    print("Smallest obstruction k=35. Sharp smaller-arm costs: 273 steps, 101 odd departures.")


def prefix(x, length):
    odds = 0
    for _ in range(length):
        odds += x % 2
        x = shortcut(x)
    return x, odds


def check_parity():
    for length in range(1, 11):
        begin = 500 + length
        counts = Counter(prefix(anchor(begin + i), length)[1] for i in range(2**length))
        assert sum(n * 2**p for p, n in counts.items()) == 3**length
    for n in range(1, 256):
        assert len(to_one(n)) - 1 <= 127
    for k in (0, 1, 35):
        x = anchor(k)
        y = x
        p = 0
        for m in range(3000):
            if 100 * p + 63 * x.bit_length() <= 63 * m:
                assert len(to_one(x)) - 1 <= m + p + 127
                break
            p += y % 2
            y = shortcut(y)
        else:
            raise AssertionError("expected the signal on this checked orbit")
    print("Integer parity checks and finite stopping table through 255 passed.")


def check_blocks():
    # Independent checks of the block count at tractable parameters.
    for block, count in ((1, 8), (2, 5), (3, 4), (4, 3)):
        length = block * count
        survivors = 0
        for i in range(2**length):
            y = anchor(7 + i)
            for _ in range(count):
                if y % (2**block) == 0:
                    break
                y, _ = prefix(y, block)
            else:
                survivors += 1
        assert survivors == (2**block - 1)**count
    print("Block-avoidance counts passed. General interval bounds are checked in Lean.")


if __name__ == "__main__":
    check_sharp_bound()
    check_parity()
    check_blocks()
