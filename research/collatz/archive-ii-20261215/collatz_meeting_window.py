"""Count certified residue classes. Run with Python 3."""
from collections import Counter

F = 12
R = 12
Q = 6
PERIOD = 2**F * 3**Q

def smaller_ancestor(x, delta, n, steps, odds):
    # For n + k*PERIOD the current value is x + k*delta.
    if x < n and delta <= PERIOD:
        return True
    if not steps or (x + 1)*2**odds >= (n + 1)*3**odds:
        return False
    if odds and x % 3 == 2:
        assert delta % 3 == 0
        if smaller_ancestor((2*x-1)//3, 2*delta//3, n, steps-1, odds-1):
            return True
    return smaller_ancestor(2*x, 2*delta, n, steps-1, odds)

def classify(n):
    x, delta = n, PERIOD
    meeting = None
    descent = False
    for i in range(F+1):
        descent |= x < n and delta <= PERIOD
        if meeting is None and smaller_ancestor(x, delta, n, R, Q):
            meeting = i
        if i < F:
            assert delta % 2 == 0
            if x % 2:
                x, delta = (3*x+1)//2, 3*delta//2
            else:
                x, delta = x//2, delta//2
    return meeting, descent

if __name__ == '__main__':
    counts = Counter()
    for r in (7,15,27,31):
        for n in range(r,PERIOD,32):
            if n % 3 == 2:
                continue
            start = n if n >= 1000 else n+PERIOD
            i, descent = classify(start)
            counts[r,'total'] += 1
            counts[r,'meeting'] += i is not None
            counts[r,'descent'] += descent
    expected = {7:(49994,40338), 15:(50782,40338), 27:(49994,40338), 31:(38568,17982)}
    for r, pair in expected.items():
        row = tuple(counts[r,key] for key in ('total','meeting','descent'))
        assert row == (62208, *pair)
        print(r, *row)
