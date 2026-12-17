"""A limitation of selecting one gap interval per half-count in A268084.

This is a counterexample to a proof strategy only. It satisfies the
conjecture. Compare Elyot Grant, On Avoiding Sufficiently Long Abelian
Squares, https://arxiv.org/abs/1012.0524, for the quadratic construction.
Here a linear term and a smaller curvature keep all runs short.

For any n let F(i) = floor(i*(n+i)/(4*n)), 0 <= i <= n. Its successive
increments form a word of n bits. The unrounded slope is between 1/4 and
3/4, so any four steps together produce one, two or three ones.
Consequently both letters have maximum run length at most three.
An abelian square of half-length d beginning at i forces
F(i) + F(i+2d) = 2*F(i+d). Before rounding, the left side minus the
right side equals d*d/(2*n). Rounding changes it by strictly less than
two, proving d < 2*sqrt(n).

Fix a letter b, a positive number t of b's per half, and a particular
group of 2t consecutive b's. To get a factor with exactly those b's one
can vary its endpoints within the two adjacent gaps. Each gap has size
at most three. This gives at most four different half-lengths and hence
at most four types for this group. There are fewer than 2*sqrt(n)
possible t's in either orientation. Keeping even a constant number of
groups per t on each axis therefore gives only O(sqrt(n)) types.
The conjecture requires a linear count. Disjoint intervals at the same
level cannot be ignored in general.

The finite check below uses two independent counts, one from the gaps
and one directly from the square definition. It needs only Python 3.
"""


def example(n):
    F = [i*(n+i)//(4*n) for i in range(n+1)]
    return ''.join(str(y-x) for x,y in zip(F,F[1:]))


def direct(w):
    """All types as (zeros,ones) in one half."""
    p = [0]
    for c in w:
        p.append(p[-1] + int(c))
    types = set()
    for d in range(1, len(w)//2+1):
        for i in range(len(w)-2*d+1):
            ones = p[i+d] - p[i]
            if ones == p[i+2*d] - p[i+d]:
                types.add((d-ones, ones))
    return types


def from_gaps(w, b):
    """Mixed types, plus the score using only one group per level."""
    g = list(map(len, w.split(b)))
    p = [0]
    for x in g:
        p.append(p[-1]+x)
    mixed = set()
    score = 0
    for t in range(1, (len(g)-1)//2+1):
        best = 0
        for i in range(len(g)-2*t):
            # Internal counts of the other letter on either side.
            x = p[i+t]-p[i+1]
            y = p[i+2*t]-p[i+t+1]
            r = g[i+t]
            X, Y = g[i], g[i+2*t]
            # Split the central gap between the halves. The two outer
            # gaps are freely trimmable. See Extremal.span.
            lo = max(1, x, y, (x+y+r+1)//2)
            hi = min(x+X+r, y+Y+r, (x+y+r+X+Y)//2)
            best = max(best, hi+1-lo)
            for d in range(lo, hi+1):
                mixed.add((d,t) if b == '1' else (t,d))
        score += best
    return mixed, score


def check(n):
    w = example(n)
    exact = direct(w)
    pure = {t for t in exact if 0 in t}
    scores = []
    for b in '01':
        mixed, score = from_gaps(w,b)
        assert mixed == exact - pure
        assert max(map(len,w.split(b))) <= 3
        scores.append(score)
    assert all(sum(t)**2 < 4*n for t in exact)
    restricted = len(pure) + max(scores)
    print(n, len(pure), *scores, restricted, n//4, len(exact))
    return restricted, n//4, len(exact)


if __name__ == '__main__':
    print('n pure score0 score1 restricted target actual')
    for n in [127, 159, 199, 255, 511, 1023]:
        result = check(n)
        if n == 159:
            assert result == (35,39,116)
