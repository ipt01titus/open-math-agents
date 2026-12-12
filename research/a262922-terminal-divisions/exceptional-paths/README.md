# A uniform power bound for constant slope denominators in A262922

Research contribution by @ipt01titus with OpenAI Codex, 13 December 2026.

**Status.** Partial result on [A262922](https://lefttosolve.com/p/oeis-a262922). This is a written proof with supporting Lean checks. The case of arbitrary mixed affine tails remains open.

## Results

Use the update modulus $m$ as time, with positive input $x_2$ and offset $R\ge4$. For an eventually affine period $T$, put $s_m=(x_{m+T}-x_m)/T$ and $w_m=(m+R-1)s_m-x_m$. A reset is an input with $x_m=m s_m$. The [proved reset-free case](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H1.lean) leaves the case with resets.

1. In a block of $H$ ordinary updates with positive slopes of constant reduced denominator $q$ and $-1\le w<36$, including the last output, one has

$$
 \log(2+H)\ll R+\log(2q).
$$

2. If $J$ is the first positive reset distance from a sufficiently late multiple of the product of the denominator lcm and the ordinary-gcd lcm, then for large $J$ the odd part of $J$ is at least $J^c$ for an absolute $c>0$. This strengthens the [earlier bound](../ordinary-divisor-primes/odd-part.md) and holds with varying $R$.

3. Write $L=\log T$ and $M$ for the number of reset residues in one period. Then as $T$ tends to infinity,

$$
 R\log\log R\ll L^{2/3},\qquad M\ge T\exp(-O(L^{2/3})).
$$

In particular $\log T\gg(R\log\log R)^{3/2}$ for growing $R$. The previous uniform exponent was $4/3$.

All constants are absolute. The new ingredient is to count possible projected trajectories with exceptional divisors. We allow exceptional divisors at nonzero indices. A complete trajectory fixes a center residue by synchronization, which saves a factor of $p$ in the count.

## 1. Set-up and integral centers

We use the [lane facts and integral projection, sections 1–3](../uniform-reset-gaps/README.md), from work building on desk notes 2386385 and 2444774–76. Write $s=n/q$ in lowest terms. On an ordinary step $g=\gcd(x_m,m)$ is fixed along all sufficiently late translates. This follows since it divides the fixed nonzero integer $qx_m-mn$ and the output is affine. At $g=1$ the input increases by $m+R$ and the slope by 1. At $g>1$ both are divided by $g$. Constant denominator implies $g\mid n$ and $(q,g)=1$. Every four ordinary updates include a division by parity. From a flat start this gives $s<6$, and the potential $w-5s<6$ is preserved. These facts apply in the mixed affine tail.

Put

$$
 W=\max(25,4\lceil\log_2(6q+1)\rceil),\quad
 h=R+W,\quad N=4096(h+50),\quad U=\operatorname{lcm}(1,\ldots,N)^3 .
$$

Then $\log U=O(N)$ by Chebyshev's bound. Every positive integer below $N^2$ has at most one prime factor above $N$, with multiplicity one. Its part supported on primes at most $N$ divides $U$, since $2\lfloor\log_\ell N\rfloor+1\le3\lfloor\log_\ell N\rfloor$ for $\ell\le N$.

We may assume $H$ exceeds $\exp(CN)$ for an arbitrarily large absolute constant $C$ and derive a contradiction. All centers $B$ are chosen with room from offsets $-\max(R,40)$ through $W+1$. For any two centers sharing the gcd word at $1,\ldots,W$, the numerator $n_1$ at offset 1 is the same. Additions leave the difference of the numerators unchanged, and divisions divide it exactly. The divisor product is at least $2^{\lfloor W/4\rfloor}>6q$, greater than the absolute initial difference.

At integral centers $B=qt$ with $U\mid t$, write $y_i=x_{B+i}-t n_i$ with $n_i$ the numerator at $B+i$. Then $|y_i|<N$ and the gcd divides $y_i$. For nonzero $y_i$ the exact gcd is $\gcd(|y_i|,|i|)$ since $|y_i|\mid t$. For negative indices from $-40$ to $-2$ a zero persists because $|i|$ divides both inputs. A zero at $-1$ must add, as division would give a reset at zero. Thus $-1$ always adds. For $R\ge8$, the strict potential gives $y_{-1}>(R-7)s_{B-1}-6\ge-6$, so $y_0>R-7\ge1$. For $4\le R\le7$, the [exact finite check](../uniform-reset-gaps/check_projection.py) gives $y_0\ge2$ by enumerating the possible integers from $-6(41-R)-36$ through 1 at offset $-40$.

Consequently $g_0=y_0$ and $y_1=1$. The positive word is fixed through $W$. Its first four indices include an even gcd, so $q$ is odd. For $4\le R\le7$ it includes factors 3 and 5 by index 25. Also $q=1$ is impossible. For $R\ge13$ use $n_0=y_0 n_1>6$. For $4\le R\le12$ the same finite check eliminates $n_1=1,\ldots,5$ by index 8.

If $p>N$ divides $q$, take $p$ consecutive centers $B=qUt'$ with consecutive $t'$. Their common $n_1$ is a unit modulo $p$, so for one of them $p\mid1+Ut'n_1$. Then $p$ divides both $x_B/g_0=1+Ut'n_1$ and $B/g_0$ since $g_0\mid U$. This contradicts the actual gcd. The centers fit because $p\le q$ and $\log(q^2U)=O(N)$.

## 2. A small family of exceptional paths

Fix a remaining prime $p\mid q$, so $3\le p\le N$ and $p\ge7$ for $R\le7$. Remove the entire $p$-part of $U$ to get $U'$. Consider all centers in the block satisfying

$$
 B=(q/p)t,\qquad U'\mid t,\qquad t\equiv r\bmod p,\qquad 1\le r<p.
$$

At offsets $-R\le i\le W$ put

$$
 z_i=p x_{B+i}-t n_i=p((i+R-1)s_{B+i}-w_{B+i}).
$$

Then $z_i\equiv-rn_i\not\equiv0\bmod p$ and $|z_i|<pN\le N^2$. At the starting index $-42p<z_{-R}<p$ because $z_{-R}/p=-s_{B-R}-w_{B-R}$. Thus there are at most $43p$ starts, independently of $R$.

The small-prime part of $g_i$ is precisely the small-prime part of $\gcd(|z_i|,|i|)$, with small meaning at most $N$. Indeed $g_i\mid z_i$ since $g_i$ divides the input and numerator. Its small part divides $U'$ and hence $B$, so it divides $i$. Conversely a common small part divides $t$ and $B$ and is coprime to $p$, so divides $x_{B+i}$ and $B+i$. This includes $i=0$.

The only other possible factor of $g_i$ is the unique prime $\ell>N$ in $|z_i|$, if present. Its inclusion or omission determines the step completely. The projected state adds $p(i+R)$ when $g_i=1$ and is divided by $g_i$ otherwise.

Call an index $i\ne0$ exceptional if $\ell>N$ actually divides $g_i$. Treat the decision at zero as a separate bit. Given $z_{-R}$, that bit and the list of exceptional indices, the entire path is determined. An impossible instruction can be dropped. A path stopped at its $k$-th exception admits the same encoding up to that point. There are exactly $h$ available nonzero indices. Thus at most $86p h^k$ encodings are needed for either complete paths with $k$ exceptions or prefixes through the $k$-th exception.

**A complete path pins $r$.** The word at $1,\ldots,W$ fixes $n_1$ by synchronization and $z_1\equiv-rn_1\bmod p$. This uses only actual paths, including those with exceptions. We do not assume residue uniqueness for a stopped prefix.

## 3. Excluding the paths with zero exceptions

First consider the paths with no exceptions away from zero. If $g_0=|z_0|$ then the possibilities for $z_1$ are

- just 1 when $R\ge8$, since $-1$ adds and $z_0/p>R-7\ge1$,
- $1,-1,pR+1,pR-1$ when $4\le R\le7$, allowing addition at $|z_0|=1$.

Each such $z_1$ determines the entire positive word in the absence of exceptions, hence permits at most one $r$. Remove these residues. The number left is at least $p-2$ for $R\ge8$ or $p-5$ for $4\le R\le7$, in either case at least $2p/7$.

For each remaining $r$ form the set $F_r$ of possible missing primes $\ell>N$ at zero on paths without exceptions away from zero. Such a missing prime divides $|z_0|$ but not $g_0$. For each of the at most $43p$ starts the negative path is fixed in the absence of exceptions. The missing-prime choice at zero then gives at most one $z_1$, which fixes $r$. Consequently

$$
 \sum_r |F_r|\le43p.
$$

Discard residues with $|F_r|>512$. At least $p/5$ residues remain, since $2/7-43/512>1/5$. For each retained residue require

$$
 U'\prod_{\ell\in F_r}\ell\mid t,\qquad t\equiv r\bmod p .
$$

This progression exists since all factors are coprime to $p$. At a center in it the missing-prime case is impossible. Indeed $\ell\mid t,z_0$ gives $\ell\mid x_B,B$ and hence $\ell\mid g_0$. Thus **every retained center needs at least one exception away from zero**. The sets were defined before restricting the progressions, so every path in a restricted progression was included in the original count.

## 4. Counting the exceptions

Take $K=\lceil\log_2 N\rceil$ and $X=N^K$. For each retained $r$ take $X$ consecutive centers in its progression. The spacing in $B$ is

$$
 S_r=qU'\prod_{\ell\in F_r}\ell .
$$

Each forced prime is below $N^2$, hence $\log(X S_r)=O(\log^2 N+\log q+N+1024\log N)=O(N)$. This justifies the original room assumption with one absolute constant. Different residues give disjoint centers. There are at least $pX/5$ centers to cover.

For a fixed path or stopped prefix, each exception requires $\ell\mid B+i$ for a prime specified by the path. Such primes are distinct because all index differences are less than $N$. A prime dividing $S_r$ divides every center in that progression, so it cannot occur at a nonzero offset of absolute value below $N$. Otherwise the exception pins a single class of the progression parameter modulo $\ell$. By the Chinese remainder theorem $k$ exceptions pin one residue modulo their product, which exceeds $N^k$. For $k\le K$ this covers at most $X/N^k$ parameters, since $X$ is divisible by $N^k$. This bound works for any starting parameter.

Write $\rho=h/N<1/4096$.

- For $1\le k<K$ use complete paths. Each encoding works for at most one $r$. The total number of covered centers is at most $86pX\sum_{k=1}^{K-1}\rho^k\le86pX/4095$.
- For at least $K$ exceptions stop at the $K$-th and allow all $p$ choices of $r$. At most $86p^2 X\rho^K$ centers are covered. Here $p\rho^K\le N\,2^{-12K}\le N^{-11}\le1/4096$.

Their sum is strictly below $pX/5$, a contradiction. This proves $\log(2+H)=O(N)=O(R+\log(2q))$. The truncation is important. Taking $X=N^h$ instead would lose a logarithmic factor in the exponent.

## 5. The odd part at the first reset

Use [the prime window in sections 1 and 3 of the odd-part note](../ordinary-divisor-primes/odd-part.md), adapting desk notes 2477888 and 2478701. Let $B$ be a late multiple of the product of the lcms of the reduced denominators and of the ordinary gcds. Write $J$ for the least positive offset of a reset and $d$ for the slope denominator at offset $\lfloor(J-4)/4\rfloor$. For large $J$ the prime window gives $d$ odd and $d\mid J$. The terminal product bound gives $R=o(\log J)$ uniformly. The earlier argument discards at most 24 initial offsets, enough for $w\ge-1$ and positive slope. The remaining first quarter has at most $1+\log_2 d$ constant-denominator blocks, with each denominator dividing $d$. Applying the new estimate to each block, allowing one boundary step per block, gives

$$
 \log J\ll R+\log(2d).
$$

Absorption of the $R$ term gives $d\ge J^c$ for an absolute $c>0$. This no longer needs a specified small prime in the initial denominator.

## 6. Counting all gaps

Here $L=\log T$ is large, $V=L^{2/3}/\log L$ and $S$ is the set of prime divisors of $T$. We recall the [smooth-label bound and terminal product estimate, sections 2 and 5](../uniform-reset-gaps/README.md). At each reset with denominator $Q$, the terminal divisions give $R=O(L)$ since $6Q\ge2^{R-6}$ and $Q\mid T$. For growing $R$ one has the stronger $\log(6Q)\gg R\log\log R$.

For $\alpha=1/3$ or $1/3-1/\log L$,

$$
 \log\prod_{\ell\in S}(1-\ell^{-\alpha})^{-1}=O(V).
$$

Indeed for $\ell\le L$ apply the Chebyshev bound on dyadic intervals, and above $L$ use at most $L/\log L$ primes. Here $\alpha$ stays bounded away from zero and $L^{1-\alpha}\le e L^{2/3}$.

In a trimmed constant-$q$ block let $P$ count the positive integers up to $12Rq$ supported on $S$. The nonzero label $b=qx-mn$ has magnitude at most $12Rq$ and is supported on $S$. A prime outside $S$ dividing $b$ would divide both modulus and input on some later translate since it divides neither $T$ nor $q$. This contradicts the fixed ordinary gcd dividing $T$. At addition $b'=b+(R-1)q-n$. At division $b'=b/g-n'$ with $n'=n/g$. Thus the type and the two signed labels $b,b'$ or $b/g,b'$ determine $n',b'$ and hence $m+1\bmod q$ by coprimality. There are at most $8P^2$ possible residues for internal steps with ordinary successor. Rankin's estimate at $1/3$ gives

$$
 8P^2\le q^{2/3}\exp(O(V))
$$

since $\log R=O(\log L)$. If $8P^2<q$, consecutiveness bounds the block length by $1+8P^2$. If $8P^2\ge q$, then $\log q=O(V)$ and the new local estimate bounds the length by $\exp(O(R+V))$.

A gap of length $D$ ending at denominator $Q$ loses $O(1+L)$ initial steps to ensure positive slopes and $w\ge-1$, by the discount after each four ordinary steps and the initial constant below $6T$. There are $O(1+L)$ denominator blocks, with $q\mid Q$. Absorbing these polynomial factors gives the **additive** bound

$$
 D\le\exp(O(R+V))+Q^{2/3}\exp(O(V)).
$$

Keeping $R$ out of the second term is essential. For $Y>1$, divide the sum of lengths of gaps with $Q\ge Y$ by $T$. There are at most $T/Q$ endpoint residues for each $Q\mid T$, since the endpoint is a multiple of $Q$. The resulting fraction is at most

$$
 \exp(O(R+V))Y^{-1/2}+\exp(O(V))Y^{-1/\log L}.
$$

For the first sum use $Q^{-1}\le Y^{-1/2}Q^{-1/2}$ and for the second use $Q^{-1/3}\le Y^{-1/\log L}Q^{-(1/3-1/\log L)}$. Both remaining divisor sums are bounded by the Euler products above.

Choose $\log Y=C_0(R+L^{2/3})$ for a sufficiently large absolute $C_0$. The fraction is below $1/2$ for large $L$. At least one reset therefore has $Q<Y$. The terminal product lower bound gives $R\log\log R\ll R+L^{2/3}$, yielding $R\log\log R\ll L^{2/3}$ by absorption for growing $R$. All gaps with $Q<Y$ now have length at most $\exp(O(L^{2/3}))$ and together cover at least $T/2$. This gives the claimed lower bound for $M$.

## Verification and limitation

[Paths.lean](Paths.lean) checks nine supporting lemmas on exceptional prime factors, spacing, congruences, path coverage, the number of inexpensive residues and the final geometric estimates. The local Lean 4.33.1 check used only propext, Classical.choice and Quot.sound or subsets thereof. The [earlier synchronization lemmas](../uniform-reset-gaps/Adaptive.lean) apply unchanged. To reproduce the supporting checks in the project's Mathlib environment, run

~~~sh
lake env lean Paths.lean
lake env lean ../uniform-reset-gaps/Adaptive.lean
python3 ../uniform-reset-gaps/check_projection.py
python3 check_paths.py
~~~

The path encoding, its application to affine tails, the analytic estimates and the assembly are written proofs. The finite examples test the counting method. They do not prove the conjecture. The argument still permits arbitrarily large odd denominators and arbitrarily many reset residues.
