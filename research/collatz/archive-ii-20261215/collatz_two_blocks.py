"""Sharp minimum over all targets y>1 congruent to 1 modulo 3^k.
Allow any smaller positive start and at most two runs of odd shortcuts.
Python 3.8+, no dependencies. Run without -O.
"""
from typing import NamedTuple


class Family(NamedTuple):
    # Simultaneously represent the target y+h*t and ancestor x+d*t, t>=0.
    y: int
    h: int
    x: int
    d: int
    blocks: int
    word: str


def children(f):
    y, h, x, d, blocks, word = f
    # After the second odd block, final reverse doublings only increase x.
    if blocks < 2:
        yield Family(y, h, 2*x, 2*d, blocks, word+'D')
    blocks += int(not word.endswith('A'))
    if blocks > 2:
        return
    if d % 3:
        t = ((2-x)*pow(d, -1, 3)) % 3
        y, h, x, d = y+h*t, 3*h, x+d*t, 3*d
    if x % 3 == 2:
        yield Family(y, h, (2*x-1)//3, 2*d//3, blocks, word+'A')


def shortest(k, limit):
    h = 3**k
    layer = [Family(1+h, h, 1+h, h, 0, '')]
    for length in range(1, limit+1):
        next_layer = []
        for f in layer:
            for g in children(f):
                y, h, x, d, _, word = g
                if x < y or d < h:
                    t = 0 if x < y else (x-y)//(h-d)+1
                    target, start = y+h*t, x+d*t
                    value = start
                    for symbol in reversed(word):
                        assert value % 2 == (symbol == 'A')
                        value = (3*value+1)//2 if value % 2 else value//2
                    assert 0 < start < target and value == target
                    assert target % (3**k) == 1
                    return length, target, start
                next_layer.append(g)
        layer = next_layer
    raise ValueError('No witness up to the supplied limit')


if __name__ == '__main__':
    expected = [3, 6, 11, 19, 19, 38, 120, 120, 166, 166, 166]
    for k, length in enumerate(expected, 1):
        result = shortest(k, length)
        assert result[0] == length
        print(k, *result)
