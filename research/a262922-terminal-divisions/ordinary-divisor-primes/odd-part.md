# The odd part of the next reset distance

This is a further consequence for the same family of centers as in [the main note](README.md). It uses the prime-window argument of @zainhash (board notes 2477888 and 2478701) and the [adaptive projections](../uniform-reset-gaps/README.md) extending the fixed-denominator argument in notes 2444774–76. It is a written proof. Here $J$ is the **first positive reset distance** from a sufficiently late center $B$ divisible by $QG$. Write $o=J/2^{v_2(J)}$.

Uniformly as $J$ tends to infinity, allowing $R$ to vary,

$$\log o\gg\frac{\log J}{\log\log J}.$$

If some fixed prime $p$ divides the slope denominator at offset 1, the stronger conclusion $o\ge J^{c_p}$ holds for sufficiently large $J$, with $c_p>0$. More precisely these lower bounds hold for the **actual reduced denominator at offset $\lfloor(J-4)/4\rfloor$**, which divides $o$.

## 1. Odd denominators on the first quarter

Put $n=\lfloor(J-4)/4\rfloor$. The last reset before $B$ was at some $B-K$ and returned at most $6K$. The discount from section 2 of the main note gives $w_B\ge-24$, and subsequently $w\ge-24$ through $B+J$. Thus $|h|\le 6R+36$.

The terminal divisions give $R=O(1+\log J)$ because the reset denominator divides $J$. In fact $R=o(\log J)$ uniformly. For growing $R$ use the terminal product bound $\log(6J)\gg R\log\log R$ of [section 5 of the previous note](../uniform-reset-gaps/README.md). A qualitative proof suffices too. In any interval of $R-6$ consecutive divisions, for each fixed $z$ the proportion of moduli avoiding every prime through $z$ tends uniformly to $\prod_{p\le z}(1-1/p)$ by periodicity. Each such divisor exceeds $z$. Integrate the proportions against $dz/z$ from 2 to any fixed bound to lower bound the average log divisor. Mertens' product estimate makes these lower bounds unbounded as the fixed bound increases, whereas the product of the divisors is at most $6J$. Bounded $R$ needs no estimate.

Use section 4 of the main note for the primes between $n$ and $2n$. At any exceptional division $g>J/8$, the same integer $l$ lies in $1,\ldots,48$ and $|Ja-il|\le 8(6R+36)$. So $a$ stays bounded and there are $O(1+R)$ exceptional offsets. There are $\gg J/\log J$ even hits in $[n,J)$, as $2\mid G$. An even denominator at $n$ would double or more at each hit, contradicting the terminal denominator bound $J$. Thus the denominator $d$ at $n$ is odd for sufficiently large $J$. All earlier denominators divide $d$, and $d\mid o$.

## 2. A local block bound independent of the ambient period

For any ordinary constant-denominator block with denominator $q$, positive slopes, and $-1\le w<36$, its length $D$ satisfies

$$\log(2+D)\ll R+W\log(2+W+R),\qquad W=\max(25,4\lceil\log_2(6q+1)\rceil).$$

If $q$ is divisible by a specified prime $p$, the right side may be replaced by $O(R+W(1+\log p))$. All the centers used to prove this block bound are actual moduli of the original affine tail, so that one can use the true gcd at these moduli.

Here is the change in the [projection proof, sections 3–4](../uniform-reset-gaps/README.md). Use $N=100(R+W+50)$ and $U=\operatorname{lcm}(1,\ldots,N)^3$. The integral centers of that proof eliminate $q=1$, the excluded small primes and any prime of $q$ above $N$ in blocks of length $q^2U+2W+100$, of log size $O(R+W)$. Thus take an allowed $p\mid q$, $p\le N$. At a fractional center $b=(q/p)t$ with $p\nmid t$, write $z_i=p x_{b+i}-t n_i$ where $n_i$ is the slope numerator. It is nonzero modulo $p$, with $|z_i|<pN$. Every internal gcd divides $z_i$.

The essential change is that primes above $pN$ cannot affect **any** of the screened steps, whatever the period. Screen only the primes in $(N,pN]$ at indices $-1,1,\ldots,W$. As before, let $t$ contain the part of $U$ prime to $p$. At the screened steps the gcd then equals $\gcd(|z_i|,|i|)$. At zero a missing prime above $N$ in $|z_0|$ is unique and of multiplicity one, since $|z_0|<N^2$. The fully divided or added successors give at most one possible residue of $t$ for $R\ge8$, or four for $R\le7$. Each missing prime gives at most four further residues: a specified successor fixes the word, hence $n_1$ by synchronization, and then $t\bmod p$. As established in the projection proof, after deleting the fully forced residues at least $2p/7$ choices remain. Summing $\log\ell$ for the exceptional primes $\ell\le p(6R+36)$ over those choices costs $O(pR)$ by Chebyshev's bound. Select a residue of cost $O(R)$ and force its exceptional primes into $t$. This leaves a candidate progression of log stride $O(R+W)$ on which a screened center is impossible.

To bound the distance needed to find a screened center, every relevant prime dividing the stride divides each center and cannot hit the screened indices. The other primes each forbid at most $W+1$ parameter classes, a fraction less than $1/2$. By splitting $(N,pN]$ into dyadic intervals and applying $\pi(x)\ll x/\log x$, the sum of those fractions satisfies

$$V\ll (W+1)\frac{1+\log p}{\log N}.$$

There are at most $N^2$ relevant primes. The odd Bonferroni truncation from the same proof at the first odd order $k\ge20(V+1)$ gives a main term at least $\frac12 X e^{-2V}$ on $X$ consecutive parameters. Its counting error is at most $(1+N^2(W+1))^{k+1}$. Thus $\log X=O((V+1)\log N)=O(\log N+W(1+\log p))$ suffices, with a large enough absolute constant. This proves both asserted block bounds since $p\le N$. No restriction on the other prime factors of $T$ is used.

## 3. Summing the blocks

Discard at most 24 initial offsets, enough to raise the lower bound on $w$ to $-1$ by one halving per four ordinary steps. The slope is positive by offset 2 since offset 1 must add. Through $n$ there are at most $1+\log_2 d$ denominator blocks. All have $W=O(1+\log d)$. Consequently, since $R=O(1+\log J)$ and $d\le J$,

$$\log J\ll R+(1+\log d)\log\log J.$$

Absorb $R=o(\log J)$ to obtain the first conclusion. If a fixed prime divides the initial denominator, it divides all subsequent denominators up to $n$. Apply the specified-prime block bound on every interval to obtain $\log J\ll R+(1+\log d)(1+\log p)$ instead. This proves the power bound for fixed $p$. These estimates still allow $J$ to be odd or to have a sufficiently large odd part.

