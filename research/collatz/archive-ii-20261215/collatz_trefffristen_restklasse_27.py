"""Rigorous finite deadlines for n=27+4096*u >=32768, n%3 != 2.

Run with Python 3, without -O. With one integer argument, print a smaller
source and the two ordinary clocks, if the search finds them by 500 steps.
With no arguments, reproduce lower bounds on the relative natural density.

Let T be the shortcut map. While all shortcut iterates so far are >=n,
each even step contributes a factor 1/2 and each odd step a factor at most
(3+1/32768)/2. After k shortcuts with p odd decisions, y/n is therefore
at most (98305/32768)^p / 2^k. An earlier descent itself gives a meeting.
A valid backward word of l shortcuts and a odd inverses produces a positive
source <= 2^l*y/3^a. Its forward ordinary duration is l+a. The tables store
the word minimizing this multiplier among useful words with a<=R. Only words
with 2^l<3^R can improve the empty word. Validity depends solely on y mod
3^R, since an even inverse doubles and an odd inverse consumes one ternary
digit. Comparing the product of both upper bounds with 1 proves a meeting.

Every permitted n has the same first 12 shortcut parities (9 odd), ending
at 137+3^9*u. Prefix decisions about backward words depend on u modulo 3^R.
At the endpoint its residue is fixed when R<=9. The next s shortcut parities
run through all binary words once as u runs modulo 2^s: after s decisions,
changing u by 2^s changes the endpoint by an odd number. The two lifts thus
have opposite next bits. This proves fairness by induction, independently
of u mod 3^R by CRT. The recurrence counts actual residue classes exactly.
k+p is the ordinary clock; a last odd shortcut exceeding the deadline is
conservatively counted unresolved. A bound on the unresolved fraction need
not equal the fraction whose true meeting time exceeds the deadline.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
import sys


def step(x):
    return 3*x+1 if x % 2 else x//2


@cache
def inverse_table(rank):
    modulus = 3**rank
    table = []
    for residue in range(modulus):
        best = (0, 0, '')
        def visit(y, length, odds, word):
            nonlocal best
            if 2**length * 3**best[1] < 2**best[0] * 3**odds:
                best = (length, odds, word)
            if odds == rank or 2**(length+1) >= modulus:
                return
            visit(2*y, length+1, odds, word+'D')
            if y % 3 == 2:
                visit((2*y-1)//3, length+1, odds+1, word+'O')
        visit(residue, 0, 0, '')
        table.append(best)
    return table


def witness(n, horizon=500, rank=8):
    if n < 2:
        raise ValueError('n must be >=2')
    table = inverse_table(rank)
    y, clock = n, 0
    while clock <= horizon:
        length, odds, word = table[y % len(table)]
        m = y
        for letter in word:
            m = 2*m if letter == 'D' else (2*m-1)//3
        if m < n and length+odds <= horizon:
            check = m
            for _ in range(length+odds):
                check = step(check)
            assert check == y and m > 0
            return m, clock, length+odds, y
        odd = y % 2
        y = (3*y+1)//2 if odd else y//2
        clock += 1+odd
    return None


def unresolved(horizon, rank):
    table = inverse_table(rank)
    modulus = len(table)
    assert 1 <= rank <= 9 and horizon >= 21
    assert max(l+a for l,a,_ in table) <= horizon
    inv2 = pow(2, -1, modulus)

    @cache
    def qualifies(k, p, length, odds):
        return 2**k * 32768**p * 3**odds > 2**length * 98305**p

    def covered(k, p, y):
        length, odds, _ = table[y % modulus]
        return qualifies(k, p, length, odds)

    eligible = unresolved_prefix = 0
    for u in range(modulus):
        x = 27 + 4096*u
        if x % 3 == 2:
            continue
        eligible += 1
        p = 0
        for k in range(13):
            if covered(k, p, x):
                break
            odd = x % 2
            x = (3*x+1)//2 if odd else x//2
            p += odd
        else:
            unresolved_prefix += 1

    last = horizon-9
    states = {(9,137 % modulus): 1}
    missing = 0
    for k in range(12, last+1):
        children = defaultdict(int)
        for (p,y), count in states.items():
            if covered(k, p, y):
                continue
            if k+p == horizon:
                missing += count << (last-k)
                continue
            children[p,y*inv2 % modulus] += count
            if k+p+2 <= horizon:
                children[p+1,(3*y+1)*inv2 % modulus] += count
            else:
                missing += count << (last-k-1)
        states = children
    return Fraction(unresolved_prefix,eligible)*Fraction(missing,2**(last-12))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    if len(sys.argv) > 1:
        print(witness(int(sys.argv[1])))
    else:
        for h,r in [(50,8),(95,8),(160,8),(500,5),(500,8)]:
            fraction = unresolved(h,r)
            if (h,r) == (500,8):
                assert fraction == Fraction("913551271212848200922569189296398604937842572116666841278725045901238558393183065469/2900389114741875697050189271192259139465860271450131888112785913240906186577094646108782592")
                assert fraction < Fraction(315, 10**9)
            print(h, r, 'unresolved <=', fraction, 'covered >=', float(1-fraction))
