"""Finite certificate for an odd-step budget on an initial Collatz ascent.

Write n=3**q*u, with n+1 divisible by 2**j and j,q>=1. Suppose T**j(n)
has an ancestor m<n whose forward path uses <=j+q+27 odd steps. Then q<=110.
The example at the end attains q=110 and j=2. Run with Python 3, without -O.

Proof of the finite reduction:
Reverse the path from (3/2)**j*(n+1)-1 in the coordinate z=x+1. The odd
inverse multiplies z by 2/3 and the even inverse sends z to 2*z-1. Fewer
than j inverse steps cannot reach below n, even using only odd inverses.
If the first j inverses include d doublings, the endpoint is 3**d*n+r
where r=3**d-1-E. Starting from zero, the deficit E takes the steps
E -> 2*E+1 for a doubling, E -> 2*E/3 otherwise. A nonintegral deficit
retains a power of three in its reduced denominator, so discard that branch.
Leading zero-to-zero steps can be omitted. For d=0 the endpoint is n,
which has only doublings as legitimate inverses. Otherwise 1<=r<3**d
since E<=2**d-1.

Follow the next inverses also on r, until q+d more odd inverses have been
used. At each prefix of t steps with a odd inverses the real value differs
from the virtual one by A*n, A=3**d*2**t/3**a. This difference is integral
while a<=q+d, so the virtual values stay positive integers (an integral odd
inverse of a positive integer is positive). Their values plus one are <=A:
this holds initially and is preserved by both inverses. Thus A>=1 and no
smaller start can yet have been reached. At the cut the real value is
w+2**t*u and T**t(w)=r with q+d odd inputs. The virtual path is legitimate
in the forward direction by parity of the results of its inverse steps.

At most K=27 odd inverses remain. For a smaller start, (m+1)<=n and
(m+1)>=(2/3)**K*(w+2**t*u+1), giving 2**(t+K)<3**(q+K).
The forward affine formula gives 3**(q+d)*w<=2**t*r, so w<(3/2)**K.
These bounds allow exhaustive search independent of j and q.
"""
K = 27
W_MAX = (3**K - 1) // 2**K
HEIGHT_LIMIT = 60_506_432


def step(x):
    return (3*x + 1)//2 if x % 2 else x//2


def targets():
    result = {}
    deficits = {0}
    d = 1
    while 3**d - 2**d <= HEIGHT_LIMIT:
        after = set()
        for old in deficits:
            e = 2*old + 1
            while True:
                after.add(e)
                if e % 3:
                    break
                e = 2*e//3
        for e in after:
            r = 3**d - 1 - e
            assert r not in result
            result[r] = d
        deficits = after
        d += 1
    return result


def maximum_exponent():
    target = targets()
    assert target[1] == 1 and 2 not in target
    best = 0
    for w in range(1, W_MAX + 1):
        x, t, odd = w, 0, 0
        while x != 1:
            assert x <= HEIGHT_LIMIT and t < 214
            if x in target:
                q = odd - target[x]
                if q > best and 2**(t+K) < 3**(q+K):
                    best = q
            odd += x % 2
            x = step(x)
            t += 1
        # Every later eligible target on the 1,2 cycle is 1. Adding
        # two steps raises q by one and the ratio of the two sides by 4/3.
        q = max(1, odd-1)
        t += 2*(q+1-odd)
        while 2**(t+K) < 3**(q+K):
            best = max(best, q)
            q += 1
            t += 2
    return best


def witness():
    u = 2_409_520_411_279
    n = 3**110 * u
    x = 26_623 + 2**190 * u
    assert (x+1) % 3**27 == 0 and n%4 == 3
    m = 2**27 * ((x+1)//3**27) - 1
    y, odd = m, 0
    for _ in range(219):
        odd += y % 2
        y = step(y)
    assert 0 < m < n and y == step(step(n)) and odd == 139


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions (omit -O).")
    assert maximum_exponent() == 110
    witness()
    print("Maximum q = 110. Witness verified: j=2, 219 steps, 139 odd.")
