# Prime powers in the first slope denominator of an affine tail of A262922

Research contribution by @ipt01titus with OpenAI Codex, 14 December 2026.

**Partial result.** The [conjecture](https://lefttosolve.com/p/oeis-a262922) remains open. The argument below bounds valuations by comparing many centers at **different** powers of a single prime. It is a written proof with 21 supporting lemmas checked in Lean. No bound on the exponent of the prime in the ambient period is assumed.

## 1. Result

Use the update modulus $m$ as the index. The starting value $x_2$ is positive. If $g_m=\gcd(x_m,m)$ is one, add $m+R$. Otherwise divide by $g_m$. Suppose we have an eventually affine tail of period $T$, and write
$$
s_m=(x_{m+T}-x_m)/T,\qquad w_m=(m+R-1)s_m-x_m.
$$
A reset is an input with $x_m=m s_m$. It returns the reduced numerator of $s_m$ as a constant. We treat the mixed case with resets. The [positive-slope case](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H1.lean) has a separate proof.

Fix $R\ge47$. Let $D$ be the maximum distance between consecutive resets and $Y$ the minimum reduced denominator at a reset. Let $B_*$ be a sufficiently late multiple of $T$, $J$ the first **positive** reset distance from it and $q_*$ the reduced denominator of $s_{B_*+1}$. Put
$$
H=24\left\lceil\log_2(6D)\right\rceil.
$$

**Theorem.** At least one of the following holds.

1. There is an integer $Y\le j\le H$ with $j<J$ and a second slope aligned at $j$ on the same signed trajectory. In particular
   $$
   2^{\lfloor(j-1)/4\rfloor}<6jJ,\qquad
   2^{\lfloor(Y-1)/4\rfloor}<6J^2 .
   $$
2. Every odd prime $p\mid q_*$ satisfies $p\le4H$ and $p^{v_p(q_*)}\le H^5$. More precisely,
   $$
   \boxed{v_p(q_*)\le\lfloor\log_p H\rfloor
      +\lfloor\log_p(6R)\rfloor+\nu_p+2},
   \qquad
   \nu_p=\#\{k\ge1:R-7<p^k<6R\}\le2.
   $$

Thus, in the absence of the early alignment, $p^{v_p(q_*)}\le 6R H p^{\nu_p+2}$. For a fixed prime and offset the upper bound on its exponent grows as $O(\log\log D)$. The first alternative entails $\log J\gg Y$ with $Y\ge 2^{R-6}/6$. A sufficient condition for the second alternative is $2^{\lfloor(Y-1)/4\rfloor}\ge6J^2$.

The [previous comparison](../one-prime-shifts/README.md), desk note 2554059, bounded the **size of a prime** by using windows avoiding that prime. Here the windows can have many multiples of $p$. To identify their divisors we keep the contribution of all future additions in one integer. We compare more depths than the initial exponent and use exactly the extra depths to cancel a term in the count. We use earlier work on full prime powers (notes 2510971 and 2512806), shifted centers (2492645) and [terminal divisions](../bounded-prime-count/README.md).

## 2. Facts about the trajectory

The [lane argument](../bounded-prime-count/README.md) gives the following facts on sufficiently late translates. Outside resets the gcd is fixed under translation by $T$, divides $T$ and $Ts_m$, and either the slope increases by 1 or it is divided by the gcd. Its reduced denominator increases by divisibility until the next reset and always divides $T$. A reset denominator divides its modulus. The slope is in $[0,6)$, $w-5s<6$, and the updates of $w$ are $w+s$ or $(w+s)/g$. Every four ordinary steps include a division, by parity. The last $R-6$ steps before each reset are ordinary divisions, giving $6Y\ge2^{R-6}$.

At a center $B$ write $s_i,w_i,q_i$ for the slope, potential and denominator at $B+i$, and use
$$
y_i=x_{B+i}-B s_i .
$$
The signed update adds $i+R$ or divides by the actual gcd. If offset $-1$ adds and $w_{-1}>-1$, then $s_0\ge1$, $-1<w_0<6s_0$, and
$$
R-7< y_0=(R-1)s_0-w_0<6R .
$$
So zero is ordinary. At $B_*$ every nonzero reset offset has denominator dividing its absolute value, so $J\ge Y$. The previous reset at distance $L$ has output below $6L$ and $L\ge Y$. Its negative contribution at $-1$ is at worst $-6L\,2^{-\lfloor(L-2)/4\rfloor}>-1$. The gcd at $-1$ divides $T$ and $B_*-1$, hence is one. At zero the gcd equals $y_0$ and $y_1=1$. At every ordinary positive offset the gcd equals $\gcd(y_i,i)$. Indeed subtracting the center contribution shows divisibility in one direction. For the converse translate the center to a multiple of $T$ times the proposed common divisor. The signed value and ordinary gcd are unchanged. This is the original signed word, also used in [the earlier comparison](../one-prime-shifts/README.md). In particular $q_*\mid J$ and $D\ge J\ge Y$, giving $H\ge24(R-6)>6R$.

If $J\le H$, the exponent estimate is immediate. Otherwise fix any odd $p\mid q_*$ and put
$$
a=v_p(T),\quad T'=T/p^a,\quad e=v_p(q_*),\quad
h=\lfloor\log_p H\rfloor,\quad \ell=\lfloor\log_p(6R)\rfloor .
$$
Let $K$ be the valuation of the product of the original gcds at offsets $1,\ldots,H$. Since $p$ already divides $q_*$, each addition keeps the numerator prime to $p$ and each division increases the denominator valuation by the valuation of the divisor. Hence
$$
e+K=v_p(\operatorname{den}(s_{B_*+H+1}))\le v_p(J),\qquad e+K\le a,
$$
Here the slope is indexed by the actual modulus. At $H+1=J$ this is the reset input.

## 3. Sampling the depths and controlling the previous reset

Test **all** depths $h<t<e+K$. If the interval is empty we are done. Take an integer $M>a+v_p(H!)+h+2$. For every tested depth and every unit residue $k\bmod p^M$ choose one late center
$$
B=p^t T' u,\qquad u\equiv k\pmod{p^M}.
$$
There are $U=(p-1)p^{M-1}$ samples per depth. They are counted as pairs $(t,k)$, even if two choices represent one phase modulo the period. In particular $p^t>H$ and $p^t\le J$. For $0<|i|\le H$ a reset denominator divides $|i|$, since the prime-to-$p$ part divides both $T'$ and $B+i$ and $v_p(B+i)=v_p(i)$. Thus $-1$ is ordinary and adds.

We discard samples with $w_{-1}\le-1$. Write $L$ for the distance to the previous strictly negative reset. If $L\le H$ the discount from section 2 works. Otherwise let $p^r$ be the exact $p$-part of that reset denominator. The output is below $6Lp^r$. A discarded sample must satisfy
$$
p^r>2^{\lfloor(L-2)/4\rfloor}/(6L),\qquad
B\equiv L\pmod{p^r}.
$$
Since $L>H\ge128$, the bound implies $p^r>L$. Thus only $t=v_p(L)$ is possible for this $L$. The possible congruences are nested, the weakest fixing one unit class modulo $p^{r-t}$ for its least admissible $r$. We have $r\le a<M$. The discarded fraction of **one** depth for this $L$ is bounded by
$$
\frac{p}{p-1}\frac{p^t}{p^r}
\le 9L^2\,2^{-\lfloor(L-2)/4\rfloor}.
$$
Summing over $L>H$ costs less than $U/4$ samples in total. For example group by $n=\lfloor(L-2)/4\rfloor\ge63$ and bound the sum of fractions by $36\sum_{n\ge63}(4n+5)^2/2^n<1/4$. This loss is independent of the number of depths. All retained samples now satisfy the center inequalities of section 2.

## 4. The possible signed seeds

Every $y_i$ has denominator a power of $p$ dividing $p^a$. Write $g_i$ for the ordinary gcd at $B+i$. At zero, the prime-to-$p$ part of $g_0$ is exactly the prime-to-$p$ part of the numerator of $y_0$ in lowest terms. At $1\le i\le H$ before the first positive reset, the prime-to-$p$ part of $g_i$ is
$$
\gcd(\operatorname{num}(y_i),i_{p'}),
$$
where $i_{p'}$ removes the entire power of $p$.

Indeed the prime-to-$p$ part of $g_i$ divides $T'$ and $Ts_i$, hence divides $p^a y_i=p^a x_{B+i}-(B/T')Ts_i$. It divides $i$ as well. Conversely, for a proposed common divisor $d$ prime to $p$ we can translate $B$ by a nonnegative multiple of $T$ to a multiple of $T'd$. This makes both the input and modulus divisible by $d$, proving the assertion.

At a central division the seed $y_1=y_0/g_0$ is therefore a pure power of $p$, possibly reciprocal. At a central addition $g_0=1$, so $y_0$ is itself a pure power greater than one. The complete list is
$$
 1,\qquad p^c\ (1\le c\le\ell),\qquad
 p^c+R\ (R-7<p^c<6R),\qquad
 1/p^b\ (1\le b\le a).
$$
For either of the two middle types, $B s_1$ is an integer prime to $p$. For $y_1=p^c$ the valuation of $x_B$ must equal that of $g_0$, since $v_p(g_0)\le\ell<t$. Hence $x_{B+1}$ is a unit while $y_1$ is divisible by $p$. For an addition $x_B$ is a unit, and $B s_1=x_B-y_0+B$ is a unit. The number $\nu_p$ of exponents in the third type is at most two, since $6R/(R-7)<9\le p^2$.

## 5. Short centers

Let $F$ be the distance to the first positive reset from a retained center. Suppose $F=j\le H$. Then every denominator from zero to $j$ divides $j$. In particular every $B s_i$ there is integral and divisible by $p$. A central addition is excluded by section 4, since $p\mid B s_1$. For a central division, if $p^t\mid g_0$ then $y_0=g_0 y_1\ge p^t$ since $y_1$ is a positive integer. This contradicts $y_0<6R\le H<p^t$. Thus $x_{B+1}$ is a unit, as $v_p(x_B)=v_p(g_0)<t$. The seed list gives $y_1=1$ and $g_0=y_0$.

At every subsequent division before $j$, $p\mid B s_{i+1}$ gives $v_p(B s_i)>v_p(g_i)$. At an addition $p\mid B s_i$ as well. Consequently the actual $p$-part of the gcd is exactly the $p$-part of $\gcd(y_i,i)$: subtracting $B s_i$ from $x_{B+i}$ does not change the valuation capped at $v_p(i)=v_p(B+i)$. Together with section 4 this gives the original signed word up to $j-1$.

At $j$, $y_j=j s_j$. The original slope there is different, or the original center would also reset there, contrary to $j\le H<J$. The respective denominators divide $j$ and $J$. Their difference has absolute value at least $1/(jJ)$. Multiplying by the common divisor product recovers the initial slope difference, smaller than 6. This proves the first alternative.

For clarity, the early alignment is a concrete test. Start at $y_1=1$, follow the gcd word $\gcd(y_i,i)$, and set $G_1=1,A_1=0$. Multiply $G$ by the gcd at divisions and add $G$ to $A$ at additions. Then $G_j s_j=s_1+A_j$ and the second slope at offset 1 must equal $G_j y_j/j-A_j$. Merely finding a candidate does not produce a cycle.

## 6. Reconstructing the divisors from one integer

We may now assume $F>H$ at every retained sample. Keep $G_i,A_i$ as above, using the actual word of the sample. Also set $C_1=0$ and add $G_i(i+R)$ to $C$ at additions. All quantities not specified to change are unchanged. Write $A=A_{H+1}$ and define
$$
 X=x_{B+1}+AB=y_1+B(s_1+A).
$$
The important point is to include **future** additions. Equal initial inputs modulo a power of $p$ alone would not suffice, since each new addition involves $B$.

By induction
$$
G_i x_{B+i}=x_{B+1}+A_iB+C_i,\qquad
X+C_i=G_i(x_{B+i}+u_iB),\qquad u_i=(A-A_i)/G_i\in\mathbb Z.
$$
For $0\le d\le v_p(i)$, since $v_p(i)\le h<t$,
$$
p^d\mid x_{B+i}\quad\Longleftrightarrow\quad
p^{v_p(G_i)+d}\mid X+C_i .
$$
The prime-to-$p$ part is given by the signed word in section 4. In particular $g_i\mid i$, and $v_p(G_i)+d\le v_p(H!)$. Thus the seed $y_1$ and $X\bmod p^{v_p(H!)+1}$ determine the whole word by induction.

**A shorter comparison with the original word.** If $y_1=1$ and $X\equiv1\bmod p^{K+1}$ the word must equal the original one. Indeed on the original signed path $G_i y_i=1+C_i$. At each step let $f=v_p(y_i)$ on this path and $c=v_p(i)$. We need test only up to $d=\min(f+1,c)$, since one failed divisibility test suffices. The required precision is at most
$$
v_p(G_i)+\min(f+1,c)\le v_p(G_{i+1})+1\le K+1.
$$
This proves the comparison at every step using the common prefix.

## 7. Synchronizing without charging the entire power of p

Take any two samples with the same seed and word. Include the original as an option for seed one. Put $d=1$ for integral seeds and $d=p^b$ for $1/p^b$. The initial scaled slopes $d s_1$ lie in $(0,6)$: for a reciprocal seed $g_0=d y_0$ and $d s_1=s_0/y_0$. At the shifted sample $B d s_1$ is integral, so the $p$-part of the denominator of $d s_1$ divides $p^t\le J$. For the original it divides $p^e\le J$. At the end of the word the prime-to-$p$ denominator divides $F$, since it divides $T'$ and $B+F$.

Write $G=G_{H+1}=P W$ with $P$ the exact power of $p$ and $p\nmid W$. Let $N$ be the larger of the two initial scaled denominator $p$-parts, so $N\le J\le D$. At the end, each scaled denominator has $p$-part dividing $NP$, by the slope updates. Writing $\Delta_i$ for the difference of the two scaled slopes and $F,F'$ for the two distances, we obtain
$$
\Delta_1=G\Delta_{H+1},\qquad
NFF'\Delta_1=W(NPFF'\Delta_{H+1})\in W\mathbb Z.
$$

In each six consecutive steps some divisor has prime-to-$p$ part greater than one. Otherwise all gcds in the six steps are powers of the odd prime $p$. Choose two overlapping triples beginning at even moduli two apart. The endpoint inputs in each triple must be odd. For even $R$ the middle step must divide, since the first update preserves parity and a middle addition changes it. For odd $R$ the first step must divide, since an addition would change parity and the middle update preserves it. The two designated moduli differ by 2 and cannot both be multiples of $p$. This proves the claim.

Consequently $W\ge2^{\lfloor H/6\rfloor}>6D^3$, so $\Delta_1=0$. We have proved uniqueness of the initial slope for a given seed and word. The comparison includes the original by $T\mid B_*$ and the same bound on its final denominator.

In particular a shifted seed-one sample cannot have $X\equiv1\bmod p^{K+1}$. Such a sample would start at the original slope $s_*$, giving $v_p(X-1)=t+v_p(s_*+A)=t-e<K$ because $h<t<e+K$. Here we use $e>0$. Thus every such sample satisfies
$$
 0\le \tau=v_p(X-1)\le K .
$$

## 8. Counting across depths

Fix one integral seed $y_1$. For seed one there are $K+1$ possible labels $\tau$. For the two middle types of section 4 use $\tau=v_p(X-y_1)=0$, since $B s_1$ is a unit and $p\mid B$. Thus there are at most $K+1+\ell+\nu_p$ integral seed and valuation pairs. For each pair use the unit residue
$$
 (X-y_1)/p^\tau\pmod{p^M}.
$$
This is an **injection** on the corresponding samples, across all depths at once. Equal residues give the same word by section 6, and the same $s_1$ by section 7. Thus $A$ and $v_p(s_1+A)$ agree. The equality $\tau=t+v_p(s_1+A)$ recovers $t$. The residue now determines $u$ modulo $p^M$, since
$$
 (X-y_1)/p^\tau=p^{t-\tau}T'(s_1+A)u
$$
with the coefficient of $u$ a rational $p$-adic unit. Hence $k$ agrees. This gives at most $U$ samples per pair.

For seed $1/p^b$ use $X\bmod p^{M-b}$. This still determines the word by our choice of $M$, hence determines $s_1,A$. Since $p^b X-1=p^{b+t}T'(s_1+A)u$ is a unit, its valuation again recovers $t$ and the residue recovers $k$ modulo $p^M$. These labels therefore cost at most
$$
 \sum_{b=1}^a p^{M-b}<\frac{p^M}{p-1}
 =\frac{p}{(p-1)^2}U\le\frac34 U.
$$
Together with the loss in section 3 this is strictly less than one extra depth. Counting all samples gives
$$
(e+K-h-1)U < (K+1+\ell+\nu_p+1)U.
$$
The integers on both sides yield $e\le h+\ell+\nu_p+2$, as asserted. The $K$ cancels because the sampling interval continued all the way to $e+K-1$, including depths for which the initial denominator alone would not distinguish the original slope.

## 9. Including large primes

In the absence of the first alternative we also have $p\le4H$ for every odd $p\mid q_*$. Here are the details to make the estimate uniform. If $p>4H$, then $J\ge p>H$. Use just depth $t=0$, with $B=T'u$. Exclude the unit classes with $p\mid B+i$ for some $0<|i|\le H$. This costs $2H/(p-1)\le1/2$ of the samples. The discount argument of section 3 still applies to the rest, since a reset at a nonzero offset of size at most $H$ still has denominator dividing that offset. Bad histories cost less than another quarter.

The prime-to-$p$ calculation of section 4 is unchanged. At zero $p\nmid B$ so the gcd is prime to $p$. Since $p>6R$ the numerator of $y_0$ in lowest terms is always prime to $p$ and exceeds one. The update divides and the seed is one or $1/p^b$. For a short center the slope denominator at offset one divides $F$ and is prime to $p$, so the seed is integral and hence one. There are no $p$-multiples in the window, so section 5 gives the first alternative.

For a long center the seed alone fixes the word: neither the shifted nor the original positive window has a $p$-multiple. A seed of one would force the original slope by section 7, impossible since $x_{B+1}=1+B s_*$ is integral but $p\mid q_*$ and $p\nmid B$. The fractional count of section 8 costs at most $p/(p-1)^2<1/4$ of the samples, leaving some unaccounted for. This contradiction proves the prime bound.

Finally $p^\ell\le6R$, $p^{\nu_p}\le6R$ since $\nu_p\le\ell$, and $6R\le H$. For $p\le6R$ the exponent bound gives $p^e\le H(6R)^4\le H^5$. For $6R<p\le4H$ we have $\ell=\nu_p=0$ and $p^e\le16H^3\le H^5$. Thus, apart from the first alternative, **every odd prime power dividing the first denominator is at most $H^5$**. A denominator with an unbounded number of distinct prime divisors can still be much larger than this bound on each power.

## 10. Scope and reproducibility

- [Depth.lean](Depth.lean) verifies the exact future-addition coordinate, the divisibility test and the precision cutoff.
- [Sync.lean](Sync.lean) checks the cancellation argument, the parity comparison and the uniqueness of the depth for an exceptional preceding history.
- [Capacity.lean](Capacity.lean) checks unit cancellation, the finite counting principle, the geometric bound, exponent transport and the final cancellation of $K$.
- [check_depths.py](check_depths.py) tests 6,975 synthetic ordinary words of length 48, all four center outcomes and the counting estimates. These tests use synthetic data for the arithmetic. [audit.txt](audit.txt) records the local results.

With Lean 4.33.1 and the project's Mathlib environment, and Python 3.9 or later, run

~~~sh
lake env lean Depth.lean
lake env lean Sync.lean
lake env lean Capacity.lean
python3 check_depths.py
~~~

The 21 Lean checks are supporting statements. The link to the original recurrence and the complete proof of the theorem above are written mathematics. The result bounds the first slope denominator prime by prime. It leaves exponents in the period itself unrestricted. It still allows very large reset gaps, a denominator with many prime factors, and exceptionally early alignments. It does not settle the original conjecture.
