# How long does the first smaller-parameter meeting take after a prescribed odd run?

Use the shortcut Collatz operation $T$, halving even values and sending odd $x$ to $(3x+1)/2$. Put $N(t)=27648t-10$, $M=19683$, $X=Mt-4$. Define $I(t)$ as the earliest $i$ with $T^iN(t)=T^jN(u)$ for some $1\le u<t$ and $0\le j\le57$. Set $I(t)=\infty$ when no such meeting exists.

Fix one pair $(p,d)$ among $(1,1),(1,2),(1,4),(1,8),(1,16),(1,32),(3,4),(3,8)$. Restrict attention to parameters in $[2^k,2^{k+1})$ with $dt\equiv p\pmod{3^{57}}$ and $v_2(X)=a$. In this note “fraction” means the number of eligible parameters with the property divided by the total number of eligible parameters in this finite interval.

**Finite result.** For $k=4096$ and $a=437$, in each of the eight families the fraction with $1299\le I(t)\le2198$ exceeds 96.4%.

**Asymptotic result.** Write $g=\log_2(3/2)$, $m=1-(\log_2 3)/2$, $v=(\log_2 3)/2$, $c=1+g/m=3.81884168\ldots$ and $s_0=v\sqrt{g/m^3}=6.41160850\ldots$. Let $k,a$ grow with $a/k\to\alpha$ for $0<\alpha<1/c$. For every fixed real $x$, the fraction with $I(t)\le ca+x s_0\sqrt a$ tends to the standard normal distribution function $\Phi(x)$. This describes frequencies across starting integers. It gives no deadline for a particular exceptional integer.

## Ingredients from the prior work

The first ten shortcut steps give $Y(t)=Mt-5$. The prior obstruction lemma (collatz_prescribed_meetings.md, final lemma) excludes a meeting through $i=a$ under the two congruences above. Thereafter, through time $10+a$, the shifted source value is $(3/2)^{i-10}X$. Every candidate from a smaller start at comparison time $j\le57$ has shifted value below $(3/2)^{47}X$. For $j\ge10$ this follows by starting with $Y(u)+1<X$; for $j<10$ the ten explicit prefix formulas give a bound of $2X$. Hence for $a\ge57$ the odd run contains no earlier meeting in that part either.

We also use the finite ancestor calculation in collatz_parameter_deadlines.py, function ancestor_cost, through its first assertion. For each positive $z$ coprime to 3 there is a positive $u$ with $T^jN(u)=z$, $j\le57$, and $N(u)<2^{40}z$. The calculation enumerates all inverse parity patterns back to $Y(u)$ of length at most 47 with at most seven odd steps, covering all unit residues modulo $3^{16}$. I reran the bound of 40. All forward values from $Y(t)$ are units modulo 3.

## Freely varying parities

At time $11+a$ the $a$ odd steps and the subsequent forced even step have produced $z_0=(3^a w-1)/2$, where $X=2^a w$ and $w$ is odd. The eligible $t$ form one arithmetic progression of stride $D=2^{a+1}3^{57}$. The stride of $z_0$ along it is odd. Any next $s$ parity bits occur exactly once per $2^s$ successive eligible parameters: after fixing one more parity, the new endpoint on that subprogression again has odd stride. For a finite interval with $H$ eligible parameters, the fraction in any event determined by these $s$ bits differs from that under equally weighted words by at most $2^s/H$. Here $H\ge\lfloor 2^k/D\rfloor$. This is a count of integer residue classes.

Let $S_s$ be the sum of the next $s$ increments, each equal to $g$ on an odd step and $-1$ on an even step. Define $L_s=ag-1+S_s$, so $X2^{L_s}$ is the height obtained by ignoring additive corrections and starting from $3^a w/2$. For the actual height $z_s$, one has $z_s\ge X2^{L_s}/2$ because $z_0\ge3^a w/4$ and forward corrections are nonnegative. A meeting by time $11+a+s$ therefore requires $L_r\le47g+1$ for some $0\le r\le s$.

Conversely, at the first $r$ with $L_r\le-41$, the products of the step multipliers from any preceding completion time through $r$ are at most one. Each additive correction at an odd step thus contributes at most $1/2$ at time $r$. Consequently $z_r\le2^{-41}X+r/2$. For $X>2^{40}r$ this implies $2^{40}z_r<X<N(t)$. The ancestor calculation now supplies an actual meeting by this time. These two crossing thresholds are constants independent of $a,k$. Both applications below have $ag-1>47g+1$ and $X>2^{40}s$.

## Finite count

For $a=437$ there are 448 initial steps through the forced halving. On equiprobable words the fraction crossing the necessary boundary within the next 850 steps is 0.016983757 (rounded). The fraction failing to cross the sufficient boundary within the next 1750 is 0.018943655. Their sum bounds the two unwanted tails. The combined finite-interval error is below $2^{-1800}$ by the formula for $H$ above. The following integer recurrence reproduces the count.

```python
def count(a, s_max, early):
    # The ideal height starts at (3/2)^a / 2.
    exponent = a - 47 if early else a
    power_two = a + 2 - 47 if early else a + 1 - 41
    powers = [3**exponent]
    for _ in range(s_max):
        powers.append(3 * powers[-1])
    counts = {0: 1}
    for s in range(1, s_max + 1):
        next_counts = {}
        threshold = 1 << (power_two + s)
        for h, count in counts.items():
            for h_new in (h, h+1):
                if powers[h_new] > threshold:
                    next_counts[h_new] = next_counts.get(h_new, 0) + count
        counts = next_counts
    return (1 << s_max) - sum(counts.values())

from fractions import Fraction
early = Fraction(count(437, 850, True), 2**850)
late = 1 - Fraction(count(437, 1750, False), 2**1750)
print(float(early), float(late), float(1-early-late))
assert 1-early-late-Fraction(1,2**1800) > Fraction(964,1000)
```

## Normal limit

Take a forward deadline $\lfloor ca+x s_0\sqrt a\rfloor$, giving $s=\lfloor ca+x s_0\sqrt a\rfloor-(11+a)$ free steps. For independent fair bits the increments have mean $-m$ and standard deviation $v$. By reversing a length-$s$ word, $S_s-\min_{0\le r\le s}S_r$ has the law of $\max_{0\le r\le s} S_r$. The latter is tight uniformly in $s$, since the strong law gives $S_r\to-\infty$ almost surely. Thus replacing the minimum by the final sum changes the normalized value by a term tending to zero in probability. By the ordinary central limit theorem, crossing either constant boundary has probability tending to $\Phi(x)$: indeed $(ms-ag)/(v\sqrt s)\to x$. Finally $a+s=ca+O(\sqrt a)$, and $c\alpha<1$ implies $2^s/H\to0$. The necessary and sufficient crossing probabilities have the same limit for the actual integers, proving the claim.
