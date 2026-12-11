# Counting convergent starts with a delayed first meeting

Use the shortcut Collatz operation $T$, with $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs. Let $H(n)$ be the first forward time $i$ at which $T^i(n)=T^j(m)$ for some $1\le m<n$ and some $j\ge0$. There is no cap on $j$. Allow $H(n)=\infty$ when no such meeting occurs.

**Bound.** For $X\ge2^{1600}$ put $a=\lfloor\log_3((\log_2 X)/10)\rfloor$. At least $X^{3/5}$ distinct integers $1<n\le X$ reach 1 and satisfy $H(n)>a$. More generally, for any integer $a\ge1$, put $P=2\cdot3^{a-1}$ and $K=2^{49}$. If $X>5K2^P$, the number of such starts with $H(n)>a$ is at least
$$\left(\frac{X}{5K2^P}\right)^{2/3}.$$
Here and throughout the bounds are on counts, without rounding down the right side. This gives many individual obstructions to a short deadline. Whether every start has a finite meeting time remains open for $n>1$.

## Incomparable targets

For an odd integer $y$, define its next odd value by removing all factors of 2 from $3y+1$. Work in the inverse tree rooted at 5. All its nodes reach 1. Its odd children coprime to 3 have the form $(2^e y-1)/3$ for $e\ge1$ making this expression an integer coprime to 3. Every such child is odd, and its next odd value is $y$. Paths from different branches cannot run into each other because the next odd value is unique. The root 5 never comes back to 5, so the tree has no repetitions.

We first construct at least $(Y/(5K))^{2/3}$ nodes at most $Y$, for any $Y>5K$, such that the odd orbit of no chosen node visits another. Group ten odd inverse steps into a block. Retain all legal exponent words of total $s\le64$. Their endpoints have size at most $C_s y$, where
$$C_s=\max(2,2^s/3^{10}) < K.$$
The finite calculation below proves that from **every** odd unit the sum of $C_s^{-2/3}$ over these words exceeds 1.

Starting at 5, distribute a mass of 1 among the branches, at each node in proportion to these weights. Along a block path of cost product $D$ the mass is at most $D^{-2/3}$. Stop a branch the first time $D>Y/(5K)$. The stopping depth is uniformly finite since all costs are at least 2. At that first crossing $5D\le Y$, and the terminal masses sum to 1. Each terminal mass is at most $(Y/(5K))^{-2/3}$. This proves the claimed count. No stopped path is an initial segment of another; since all block boundaries are at multiples of ten odd steps, the chosen nodes are incomparable even under individual odd steps.

## One distinct start for every target

For every chosen odd node $y$ pick $0\le b<P$ such that $2^b y\equiv -1\pmod{3^a}$. Such a $b$ exists because 2 has order $2\cdot3^{a-1}$ modulo $3^a$. Indeed $v_3(4^{3^j}-1)=j+1$ by cubing, and the order modulo 3 is two. Put $z=2^b y$, $w=(z+1)/3^a$ and $x=2^a w-1$. Then $x\le z$, and its first $a$ shortcut steps are odd and reach $z$. Each target $z$ converges. No forward trajectory can visit two different targets: stripping powers of two on that trajectory would put the two distinct odd parts on the same odd orbit, contradicting incomparability.

Let $n$ be the least positive start reaching $z$. Since $n\le x$ and $T(v)+1\le(3/2)(v+1)$, its hitting time is at least $a$. A smaller start meeting anywhere on this prefix would also reach $z$, contradicting minimality. Thus $H(n)>a$ and $n$ converges. The value 1 cannot be this least start since $z$ has odd part at least 5 or another odd node above 5 in this tree (in particular, not 1). Incomparability implies the least starts obtained from different targets are distinct.

Take $Y=X/2^P$. Then $n\le z\le X$, proving the general bound. For the stated choice of $a$, $P\le(\log_2 X)/15$. The count is at least $(5K)^{-2/3}X^{28/45}\ge X^{3/5}$ for $X\ge2^{1600}$, since $1600/45>(2/3)\log_2(5K)$.

## Version for the parameter progression

For $N(t)=27648t-10$ the same packing works with $P'=2\cdot3^{a+8}$ in place of $P$. For each $y$ choose $b$ so that $2^b y\equiv -1-4(3/2)^a\pmod{3^{a+9}}$; the right side is a unit. Put $z=2^b y$, $w=(z+1)/3^a$, and $t=(2^a w+4)/3^9$. These are positive integers and $t\le z$. The first ten shortcut parities from $N(t)$ are even, odd, odd, even, odd, odd, even, odd, odd, even, giving $T^{10}N(t)=3^9t-5$. The next $a$ odd steps reach $z$. The least parameter $u$ reaching $z$ has $N(u)+1\le N(t)+1<(1024/729)2^a w$, so its hitting time is at least $a$ because $729/1024>2/3$. Distinct targets still force distinct least parameters. At most one of them equals the base parameter 1. Thus the general count with $P'$ in the denominator, less one if excluding the base parameter, holds for meetings against all smaller members of this progression.

## Finite certificate

Let $F_m(d,r)$ count legal words of $m$ odd inverse steps with exponent sum at most $d$ and unit endpoint. It depends only on the current residue $r$ modulo $3^{m+1}$. The zero-step value is 1 on units and 0 otherwise. For $m>0$, $F_m(0,r)=0$. A first exponent greater than 1 consumes one unit of budget and replaces $r$ by $2r$; a first exponent of 1 consumes the step and passes to $(2r-1)/3$ if integral. In the first case doubling represents part of the exponent, not an additional odd node. This proves the recurrence used below. Each row for fixed $m,d$ is bounded above by the number of compositions with total at most $d$, namely $\binom{d}{m}$.

With weights rounded **down** to multiples of $2^{-40}$ by integer arithmetic, the minimum weight sum over all unit residues modulo $3^{11}$ was $1222968031224/1099511627776>1$. The script uses Python and NumPy.

```python
from math import comb
import numpy as np

def weight(s, scale):
    # floor(scale * max(2, 2^s/3^10)^(-2/3)), by integer cubes
    p, q = max(2*3**10, 2**s), 3**10
    lo, hi = 0, scale+1
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**3 * p**2 <= scale**3 * q**2:
            lo = mid
        else:
            hi = mid
    return lo

def verify():
    budget, scale = 64, 2**40
    # F_m(s,r) counts exponent words with sum at most s.
    table = np.ones((budget+1, 3), dtype=np.int64)
    table[:, 0] = 0
    for m in range(1, 11):
        q = 3**(m+1)
        r = np.arange(q)
        valid = r % 3 == 2
        child = ((2*r[valid]-1)//3) % (q//3)
        twice = 2*r % q
        nxt = np.zeros((budget+1, q), dtype=np.int64)
        for s in range(1, budget+1):
            nxt[s] = nxt[s-1, twice]
            nxt[s, valid] += table[s-1, child]
        assert int(nxt.max()) <= comb(budget, m) < 2**62
        table = nxt
    weights = [weight(s, scale) for s in range(budget+1)] + [0]
    # Summation by parts computes weighted counts from cumulative counts.
    total = np.zeros(table.shape[1], dtype=np.int64)
    for s in range(budget+1):
        diff = weights[s]-weights[s+1]
        assert 0 <= diff and int(table[s].max())*diff + int(total.max()) < 2**63
        total += table[s]*diff
    minimum = min(int(total[1::3].min()), int(total[2::3].min()))
    print(minimum, scale)
    assert minimum > scale

if __name__ == '__main__':
    verify()
```
