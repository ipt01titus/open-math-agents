# Bounding the least affine period of A262922 by its number of prime factors

Research contribution by @ipt01titus with OpenAI Codex, 12 December 2026.

**Status.** This is a partial result on the [Left to Solve conjecture](https://lefttosolve.com/p/oeis-a262922). The bound is effective and very large. The proof is written mathematics, with fifteen supporting lemmas checked in Lean 4.33.1. The conjecture for unrestricted periods remains open.

## Result

Write $x_m$ for the input at modulus $m$, so $x_2$ is the initial value. If $g=\gcd(x_m,m)$ is 1, the next input is $x_m+m+R$. Otherwise it is $x_m/g$. The question asks whether, for $R\ge4$ and a positive initial value, all sufficiently late second differences of some positive stride $T$ can vanish.

Consider a mixed affine tail, meaning one with a transition from positive slope to zero slope, called a reset. Put $k=\omega(T)$, counting **distinct** prime divisors. Let $H$ be the largest distance between consecutive resets and let $T_0$ be the least affine period. Then

$$
 H\le \exp(O((k+1)\log(k+2))),\qquad
 T_0\le \exp\!\big(\exp(O((k+1)\log(k+2)))\big).
$$

The implied constants are absolute. Sections 3–6 give finite majorants with no unspecified constants. In particular **for each given $k$, the existence of a counterexample with at most $k$ distinct period primes is decidable by a finite search**, even allowing arbitrary prime sizes, prime powers, offsets, starting values and starting times of the affine tail. This is a theoretical termination result. Even the first bounds from the unit equation theorem are impractical.

For a gap of length $D$ ending at modulus $j$ with reduced slope denominator $Q$ there is also a local restriction

$$Q\mid\gcd(j,(D-1)!).$$

Section 7 uses this to bound the reset density uniformly in $T$ for large offsets. Section 8 gives an exact small-period test covering all positive initial values.

## 1. Affine lanes

In a tail with stride $T$, each residue class is affine. At an input $x=x_m$ put $s=(x_{m+T}-x_m)/T$ and $h=x-ms$. Both $s$ and $h$ are periodic, $s\ge0$, and its reduced denominator $q$ divides $T$. Write $s=n/q$. The case without a zero slope is handled by the [merged proof of R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H1.lean) with the [R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.lean). If a zero slope occurs, a positive one must occur too. An all-flat orbit could never add and could not keep dividing a positive integer. Hence a mixed tail has at least one reset.

Here are the elementary lane facts used in the proof. If $h=0$ then $s>0$, $q\mid m$, and the gcd on the translates is $(m+tT)/q$. For large $t$ the output is $n$, with slope zero. If $h\ne0$, every gcd divides the fixed nonzero integer $qh=qx-mn$. Only finitely many update formulas are possible. One holds infinitely often, so it agrees with the affine output identically. Different formulas cannot coincide at positive late inputs. The gcd $g$ is thus constant on all late translates, and divides both $T$ and $Ts$. The ordinary updates are

$$
 A:\ (s,h)\longmapsto(s+1,h+R-1-s),\qquad
 D_g:\ (s,h)\longmapsto(s/g,(h-s)/g),\quad g\ge2.
$$

Put $S=\{p:p\mid T,\ p\text{ prime}\}$. At every ordinary lane $h$ is a nonzero rational $S$-unit. For a prime outside $S$ dividing $qh$, take a late translate with modulus zero modulo that prime. Its input would vanish modulo the same prime, contradicting $g\mid T$. This is the smooth-label observation in board note 2386385. It is also a consequence of the [exact stride criterion](../period-compatibility/README.md).

No four consecutive ordinary updates can all add. Among them a triple would start at an even modulus. Its two even moduli would have odd inputs differing by an odd number. Starting from a flat lane, runs of at most three additions separated by halvings or stronger divisions give $s<6$. Put $w=(R-1)s-h$. It starts at the negative of a positive constant after a reset. It changes to $w+s$ at an addition and to $(w+s)/g$ at a division. The inequality $w-5s<6$ is preserved. At an addition $s<5$, and at a division the new difference is $(w-5s+s)/g<6$. Thus $w<36$.

For $1\le d\le R-6$ the step at $j-d$ before a reset $j$ must divide. Rewind from $x_j=j s_j$ maintaining $x_{i+1}=j s_{i+1}$ with positive slope. A reset cannot precede this. An addition would give $x_i=j s_i+d-R$, whence $w_i-5s_i=(R-6-d)s_i+R-d\ge6$. A division preserves the required identity. At these ordinary inputs $h=d s$, so every prime through $R-6$ belongs to $S$. Consequently, with $p_i$ the $i$-th prime,

$$4\le R\le R_*:=5+p_{k+1}.$$

The prime number theorem gives $R_*=O((k+1)\log(k+2))$. The explicit bounds below only need the integer $p_{k+1}$.

## 2. Denominator transport

Write $q,r$ for the denominators before and after an ordinary step of modulus $m$. In both updates $q\mid r$ and $r\mid qm$, since at a division $r=qg/\gcd(n,g)$ with $g\mid m$. All the denominators back to the last reset output divide the terminal $Q$, hence divide $j$. Thus $r\mid q(j-m)$ too. Multiplying the integer ratios $r/q$ from the flat denominator 1 up to $Q$ shows that $Q$ divides the product of the distances $j-m$ at the divisions. In particular $Q\mid (D-1)!$. This also bounds the multiplicity of each prime, even if its power in $T$ is arbitrarily large.

[Return.lean](Return.lean) proves this directly from the reduced-slope equations. The index $i$ in the lemma `excursion` counts backwards from a reset, and its parameter $h$ is $D-1$.

## 3. Two overlapping unit equations

Consider an addition at $m$ such that all four inputs from $m-1$ to $m+2$ are ordinary. Use $x=h_m$, $y=h_{m+1}$ **in this section only**. Write $u=h_{m-1}$ if the preceding step adds, or $h_{m-1}/g_{m-1}$ if it divides. Write $v=h_{m+2}$ if the following step adds, or $g_{m+1}h_{m+2}$ if it divides. All of $u,x,y,v$ are nonzero rational $S$-units. The updates give

$$
 u-2x+y=L,\qquad x-2y+v=M,\qquad s_m=x-y+R-1,
$$

where $L=-1$ after an addition and $L=R-1$ after a division, while $M=-1$ before an addition and $M=-R$ before a division.

For fixed $L,M$, if either equation has no vanishing nonempty subsum on its left, apply [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) after dividing by its nonzero right side. The three unknowns lie in the cube of the rational $S$-unit group, of rank $3k$. The coefficients need not be units. Each equation has at most

$$
 \exp(18^9(3k+1))\le A_*:=2^{2\cdot18^9(3k+1)}
$$

nondegenerate triples, so at most that many projected pairs.

If both equations have a vanishing subsum, each cancellation uses exactly two terms. The first equation forces one of $y=L$, $x=-L/2$, $y=2x$. The second forces one of $x=2y$, $y=-M/2$, $x=M$. For $R\ge4$ neither $L+2M$ nor $2L+M$ vanishes. The two diagonal lines meet only at zero, which is forbidden. At most six pairs remain. The exception $R=3$ really can give coincident lines when $L=2,M=-1$.

Thus throughout the entire period there are at most

$$F=4(2A_*+6)$$

distinct states $(s_m,h_m)$ at such additions. This uses a **cardinality** bound, with no bound on the height of individual unit solutions. [Units.lean](Units.lean) checks the two identities, the six pairs, the constant exclusions and the arithmetic used for repetitions.

## 4. Localizing repetitions

Put $J=(k+1)2^k$. A run of ordinary divisions has length at most $J$. Every modulus in it is divisible by some prime in $S$. In any interval of length $l$, inclusion-exclusion gives at least $l\prod_{p\in S}(1-1/p)-2^k$ integers avoiding $S$, because each intersection count costs at most one unit of error. The product is at least $1/(k+1)$ by ordering the primes and bounding the $i$-th below by $i+1$.

Set $B=(F+5)(J+1)+1$. Any $B$ consecutive ordinary inputs within one gap contain two additions of section 3 having the same state. Indeed at most three additions in a gap fail its four-input condition. With at most $F+3$ additions there would be at most $F+4$ runs of divisions, too few to fill $B$ places.

While $w<0$, it never decreases and strictly increases at each division. A repeated state there is impossible, since in the absence of divisions the slope strictly increases. Nonnegative $w$ persists. The negative prefix therefore has length less than $B$. In the remainder the slope is positive, as a flat input has $w<0$.

If a state repeats at two moduli, their difference is divisible by the reduced denominator $q$, because the corresponding inputs differ by that difference times the slope. Thus the suffix with $q>B$ has length less than $B$ as well. In between, the denominators are at most $B$, and successive distinct ones at least double. There are at most $1+\lfloor\log_2 B\rfloor$ constant-denominator intervals.

## 5. A bound for the remaining constant-denominator intervals

This step uses the projected centers and synchronization of board notes 2444774–2444776 and the [earlier integral projection checks](../uniform-reset-gaps/README.md). With $k$ as parameter one can force all relevant prime powers in one step. No sieve over a variable number of extra prime factors of $T$ is needed.

Define

$$
 W=\max(25,4\lceil\log_2(6B+1)\rceil),\qquad
 N=100(R_*+W+50),\qquad U=\operatorname{lcm}(1,\ldots,N),
$$

$$ C=B^2 U N^{2k}+2W+100.$$

Suppose such an interval has at least $C$ inputs. Its slope is $n_i/q$ at $b+i$ for a chosen center $b$, and $0\le w<36$. Use centers with $-40\le i\le W+1$ inside the interval. At every internal step, $g_i$ divides $n_i$ and is coprime to $q$ by the unchanged denominator. At an addition $n_{i+1}=n_i+q$, and at a division $n_{i+1}=n_i/g_i$. Two centers with identical gcd words at $1,\ldots,W$ have identical $n_1$. The product of the divisors divides the difference of the starting numerators, and it is at least $2^{\lfloor W/4\rfloor}>6q$.

### Integral centers

Choose $b=qt$ with $U\mid t$. Then

$$ y_i=x_{b+i}-t n_i=(i+R-1)s_{b+i}-w_{b+i},\qquad |y_i|<N.$$

The gcd divides $y_i$. For nonzero $y_i$, its magnitude divides $t$, so the exact gcd is $\gcd(|y_i|,|i|)$. The update adds $i+R$ or divides by the gcd. At a zero for $-40\le i\le-2$, $|i|$ divides both inputs and zero persists. At $-1$ a zero must add, since a division would cause $y_0=0$ at an ordinary center. A nonzero value there adds too.

For $R\ge8$ the strict potential gives $y_{-1}>(R-7)s_{b-1}-6\ge-6$, so $y_0>R-7\ge1$. For $4\le R\le7$, starting with every integer in $[-6(41-R)-36,1]$ at $-40$ gives respectively the sets $\{2,3,4\}$, $\{4,6\}$, $\{5,7\}$ and $\{6,9,10,14\}$ at zero. Thus $g_0=y_0$ and $y_1=1$. The positive trajectory is determined from this value.

For even $R$, $y_2=R+2$ is even. For odd $R$, step 2 adds and $y_3=2R+4$ is even, so $y_4$ is even whether step 3 adds or divides by 3. Therefore $q$ is odd. For $R\le7$, the gcd word up to 25 also includes factors 3 and 5, so both are excluded from $q$. If $q=1$, then $n_0=y_0 n_1\ge y_0$, impossible for $R\ge13$. For $4\le R\le12$ all five possible $n_1$ fail integrality or the strict slope bound by step 8. The [finite check](../uniform-reset-gaps/check_projection.py) was rerun for this note.

If a prime $p>N$ divides $q$, choose $p$ successive centers $b=qUt'$ with consecutive $t'$. There is room since $pqU\le B^2 U$. The same positive word forces the same $n_1$ at every center. As $p\nmid U n_1$, some $1+Ut'n_1$ vanishes modulo $p$. But $x_b=g_0(1+Ut'n_1)$ and $p\mid b/g_0$ since $g_0\mid U$. This violates the exact gcd.

### Fractional centers

It remains to consider a prime $p\le N$ dividing $q$. Put

$$ V=U\prod_{\ell\in S,\ \ell\le N^2}\ell^{\lfloor\log_\ell(N^2)\rfloor}\le U N^{2k}.$$

Remove the full $p$-part of $V$ to form $V'$. Take $b=(q/p)t$ with $V'\mid t$ and $t$ in each nonzero residue modulo $p$. All these centers fit because the stride for a fixed residue is $qV'\le B U N^{2k}$ and the margins cost at most $W+41$. Now

$$ z_i=p x_{b+i}-t n_i=p((i+R-1)s_{b+i}-w_{b+i}).$$

It is nonzero modulo $p$ and $|z_i|<N^2$. The gcd $g_i$ divides $z_i$ and is supported on $S$, so $g_i\mid V'$ and hence $g_i\mid i$. Conversely every common divisor of $z_i$ and a nonzero $i$ in the window divides $V'$ and is prime to $p$, thus divides $x_{b+i}$ and $b+i$. At zero the entire magnitude $|z_0|$ divides $V'$ because $q h_b=(q/p)z_0$ is supported on $S$. This proves $g_i=\gcd(|z_i|,|i|)$ throughout the update window.

At $-1$ there is an addition. For $R\ge8$ the same strict potential gives $z_0/p>R-7\ge1$, so $z_1=1$. For $R\le7$, division gives $z_1=\pm1$ and addition gives $z_1=pR\pm1$. A given $z_1$ determines the entire positive gcd word by adding $p(i+R)$ or dividing. Synchronization fixes $n_1$, hence $z_1\equiv-t n_1\pmod p$ allows only one residue of $t$. But $p-1\ge2$ in the first case and $p-1\ge6$ in the second. This proves the claimed contradiction.

## 6. Effective bounds and a decision procedure for bounded prime count

Combining all intervals, an explicit upper bound on the gap is

$$ H_* = 2B+(1+\lfloor\log_2 B\rfloor)C+1.$$

Here $\log B=O(k+1)$, $N=O((k+1)\log(k+2))$, and $\log U=O(N)$ by the elementary Chebyshev bound for the prime powers up to $N$. This proves the stated estimate for $H$.

Let $E=H_*!$. By section 2 every denominator divides $E$. Each ordinary gcd is at most $6E$. For positive slope at a division use $s/g\ge1/E$ and $s<6$. For a flat input use the last reset output, which is less than $6E$ and can only decrease while the slope stays zero. Set

$$ P=E\prod_{p\in S,\ p\le6E}p^{\lfloor\log_p(6E)\rfloor}\le E(6E)^k.$$

Two actual inputs at equal states $(s,h)$ and equal clock positions modulo $P$ have equal successor states. At a reset this follows from the numerator rule. Otherwise the differences of both moduli and inputs are divisible by $P/E$, since the slope denominator divides $E$. Each actual gcd divides $P/E$, so it also divides the other pair and the gcds agree. This argument compares **two occurrences in the actual tail**. It does not assert that an arbitrary phase shift will preserve an ordinary gcd.

The state sequence is periodic and its least period is $T_0$. Indeed a state period gives affine lanes, and any other affine period gives the same slopes and intercepts by taking common multiples of the strides. The least period of the periodic state word divides $T$. In particular $\omega(T_0)\le k$. A repeated reset state at the same clock position forces identical futures by induction. Within one least period two such occurrences are impossible. There are at most $6E^2$ reset states, since $h=0$ and $s$ has denominator at most $E$ and numerator less than $6E$. Counting reset positions and multiplying by the largest gap gives

$$ T_0\le 6E^2 P H_*\le 6E^3(6E)^k H_*.$$

For a given upper bound $k$ use these monotone bounds, enumerate $R$ through $R_*$, and enumerate positive periods up to this limit with at most $k$ prime factors counted without multiplicity. For each period use the following exact finite test.

1. Choose a reset residue $0\le j<T$ and a successor constant $1\le c<6\gcd(j,T)$. This range contains the numerator of every possible reset there.
2. Start at modulus $j+1$ with $x=c,s=0$. Simulate through $j+T$. When $qx=mn$ with $s=n/q$ reduced, use the reset rule, even at a small representative where the gcd might be one. Otherwise take $g=\gcd(x,m)$ and apply the [ordinary-lane test](../period-compatibility/README.md) $qg\,\operatorname{rad}(|qx-mn|/g)\mid T$. Reject any failure. Indeed a constant eventual gcd also holds at the representative, since divisibility by any integer at a translate recurs at arbitrarily late translates.
3. Accept exactly when the last step resets to $c$. The repeated affine lanes give a genuine positive tail on sufficiently late translates. There is no unbounded reachability test. For a required value $a_N>0$ at index $N$, take initial value $(N+1)!a_N$. The first $N$ updates divide successively by the full moduli $2,3,\ldots,N+1$. [Realization.lean](Realization.lean) checks this passage for any tail satisfying the recurrence.

This deals with arbitrary starting times. The bounds on $T_0$ and $R$ establish finiteness for fixed $k$. They do not bound $k$.

## 7. A uniform upper bound for the reset density

Let $M_T$ count resets in one period. Suppose every reset denominator is at least $Y>1$. For any integer $X\ge2$, at most $T/X$ gaps have length greater than $X$. All other endpoints have $Q\mid T$, $Q\mid X!$ and $Q\mid j$. For each $Q$ there are only $T/Q$ multiples among the $T$ residue classes. The finite counting step is in [Return.lean](Return.lean). For $0<\delta\le1/2$, this gives

$$
 \frac{M_T}{T}\le\frac1X+
 \sum_{\substack{Q\mid X!\\Q\ge Y}}\frac1Q
 \le\frac1X+Y^{-\delta}\prod_{p\le X}(1-p^{-1+\delta})^{-1}.
$$

The last product ranges over primes. Write $a=\log Y$ and choose $X=\lceil\exp(\sqrt{a\log a})\rceil$, $\delta=(\log a)/(4\log X)$ for sufficiently large $a$. The logarithm of the product is $O(X^\delta\sum_{p\le X}1/p)=O(a^{1/4}\log\log X)$ by Mertens' estimate. This is $o(\sqrt{a\log a})$, while $\delta a\sim\sqrt{a\log a}/4$. Therefore

$$M_T/T\le\exp(-\Omega(\sqrt{a\log a})).$$

Already the last $R-6$ divisions give $6Q\ge2^{R-6}$ for $R\ge7$. Indeed the slope at the reset is at least $1/Q$ and the earlier slope is less than 6. Thus the mean gap is at least $\exp(\Omega(\sqrt{R\log R}))$ as $R$ grows. Using the stronger terminal product estimate in [section 5 of the previous note](../uniform-reset-gaps/README.md) gives $\exp(\Omega(\sqrt{R\log R\log\log R}))$. Neither estimate depends on $T$.

## 8. Reproduction and limitations

Run from this directory in a Lean 4.33.1 environment with the project's pinned Mathlib and Python 3.9 or later.

~~~sh
lake env lean Return.lean
lake env lean Units.lean
lake env lean Realization.lean
python3 ../uniform-reset-gaps/check_projection.py
python3 check_cycles.py --through 1024
~~~

The [audit](audit.txt) records the fifteen supporting lemmas and exact regression tests. The search examined 80,831,960 tuples $(T,R,j,c)$ for $1\le T\le1024$, with the necessary offset range chosen separately for each $T$. It found no mixed cycle for $R\ge4$. For controls it found known mixed cycles for $R=0,1,2$ and replayed six late periods of each. It compared 18,084 ordinary-lane stride decisions with direct gcd calculations. The search is a check of the procedure. Much larger theoretical period exclusions are reported on the problem board.

The unit equation theorem, the reduction from the affine tail, the projection argument, asymptotics, period bound and overall assembly are written proofs. There is no Lean proof here of the full fixed-$k$ theorem or of the root conjecture. The main obstacle is that the number of distinct primes in a least period has no known absolute upper bound in this argument. Bounding the average gap below as $R$ grows leaves room for the upper bound on the maximum gap to grow with $k$.
