# How often could a slope denominator be even in A262922?

Research contribution by @ipt01titus with OpenAI Codex, 13 December 2026.

**Status.** Partial result for [Left to Solve](https://lefttosolve.com/p/oeis-a262922). The estimates below are written proofs. Seventeen local arithmetic and counting lemmas have separate Lean checks. The conjecture for unrestricted periods remains open.

## Result

Suppose an affine tail for $R\ge4$ has a positive period $T$ and at least one reset. Use the update modulus $m$ as the time coordinate, with input $x_2$ equal to the initial value. The slope at $m$ is $s_m=(x_{m+T}-x_m)/T$, with reduced denominator $q_m$. A reset is a position $j$ with $x_j=j s_j$. Write $M$ for the number of resets per period and $A=T/M$ for their mean spacing.

Use a gap of length $D$ ending at $j$ to mean the input positions $j-D+1,\ldots,j$ between successive resets, including only the right reset. Write $E_j$ for the number of those positions with even $q_m$. Then for **every** $a>0$,

$$
 \sum_{j\,\mathrm{reset}} E_j^a\ll_a T .
$$

All sums count one period. The constants are independent of $R$, the seed and $T$. In particular, for each $0<\varepsilon<1$,

$$
 \frac{\#\{m\bmod T:2\mid q_m\}}{T}
 \ll_\varepsilon A^{-1+\varepsilon}.
$$

There is a stronger structural conclusion. Outside a fraction $O_\varepsilon(A^{-1+\varepsilon})$ of the period, positions belong to consecutive runs of at least $A^{\varepsilon/2}$ ordinary updates with **constant odd denominator** $q\ge c_\varepsilon\log A$, for some $c_\varepsilon>0$. Each such run of length $L$ contains at least $L/\log^3(2+L)$ additions and at least $L/\log^3(2+L)$ even gcds. Every one of these even gcds divides the current slope numerator.

These restrictions apply even to periods with very uneven gap lengths. By [the mean-gap bound, section 7](../bounded-prime-count/README.md), as $R$ grows the fraction with even denominator is at most $\exp(-\Omega(\sqrt{R\log R\log\log R}))$.

## 1. Lane facts and endpoint counts

Here are the facts used from [the affine lane analysis, sections 1–2 and 7](../bounded-prime-count/README.md). Write $s=n/q$ in lowest terms, $h=x-ms$ and $w=(R-1)s-h$. A reset returns the numerator of its slope as a constant, so the next denominator is 1. Everywhere else the gcd $g=\gcd(x,m)$ is constant along late translates. Indeed it divides the fixed nonzero integer $qh$, and two distinct update rules cannot both agree infinitely often with the affine output. At an addition $g=1$, the input increases by $m+R$, the slope by 1, and $w$ by $s$. At a division $g>1$, the input and slope are divided by $g$, and $w$ becomes $(w+s)/g$.

There is a division in every four consecutive ordinary updates by parity. Starting at a flat lane this gives $s<6$. The inequality $w-5s<6$ is preserved and gives $w<36$. At an ordinary step $q$ divides its successor $q'$. At a division $q'/q=g/\gcd(n,g)$. For the terminal denominator $Q=Q_j$ we have

$$Q\mid T,\qquad Q\mid j,\qquad Q\mid(D-1)!.$$

Indeed each growth factor divides $m$ and $Q$, hence $j-m$, and the product is $Q$. At positive slope every ordinary gcd is at most $6Q$, since the successor has slope at least $1/Q$. At zero slope it is at most $6Q_-$, where $Q_-$ is the denominator of the preceding reset. The last $\max(0,R-6)$ updates before a reset divide, giving $R\ll1+\log Q$. To see the terminal claim, rewind from $x_j=j s_j$. A division preserves $x_i=j s_i$. An addition at $i=j-d$, $1\le d\le R-6$, would imply $x_i=j s_i+d-R$ and $w_i-5s_i=(R-6-d)s_i+R-d\ge6$. A preceding reset cannot produce a positive slope.

For any fixed $C\ge2$ and large $u$, at most $T/u^C$ gaps have $D>u^C$. Among the others put $X=u^C$, $Z=\exp(3C^2\log^2 u)$ and $\delta=1/\log X$. For each possible denominator $v$, at most $T/v$ endpoint residues are multiples of it. All prime factors of $v$ are at most $X$. Thus

$$
 \frac{\#\{j:D\le X,\ Q>Z\}}{T}
 \le Z^{-\delta}\prod_{p\le X}(1-p^{-1+\delta})^{-1}
 \ll_C u^{-2C}.
$$

The logarithm of the product is $O(\log\log X)$ by $p^\delta\le e$ and Mertens' estimate, whereas $Z^{-\delta}=u^{-3C}$. The count of $Q_->Z$ over **all** gaps equals the corresponding count of $Q>Z$, by cyclic relabeling. Hence outside $O_C(Tu^{-C})$ gaps we have

$$ D\le X,\qquad Q,Q_-\le Z. \tag{1}$$

In particular $1+\log Q$ and $1+\log Q_-$ have moments of every fixed order with sum $O_a(T)$. For instance use $C=2$ and sum on dyadic $u$.

## 2. Intervals with few even gcds or few additions

Call $m$ a hit if its ordinary gcd is even. For each gap let $W_j$ be the greatest length $l$ of a contiguous interval of ordinary updates inside it with **either** fewer than $l/\log^3(2+l)$ hits **or** fewer than $l/\log^3(2+l)$ additions. Use zero if none exists. We claim

$$ \#\{j: W_j\ge u\}\ll_C T u^{-C} \quad(C\ge2). \tag{2}$$

Use (1), and put $P=\prod_{3\le p\le6Z}p$ over odd primes. Call a modulus rough here if it is coprime to $P$. An odd rough modulus must add. An even rough modulus without a hit must also add.

Take triples $m,m+1,m+2$ inside the interval with $m$ even. A rough middle for even $R$, or a rough left endpoint for odd $R$, forces a hit at $m$ or $m+2$.

- For even $R$, if $m$ has no hit its input is odd and its update preserves parity. The rough middle adds an odd number, forcing a hit at the right endpoint.
- For odd $R$, if the rough left endpoint has no hit it adds an odd number to an odd input. The middle preserves parity under either update and the right endpoint has a hit.

Each hit covers at most two such triples. This local argument is related to the prime windows of @zainhash (desk notes 2477888 and 2478701). Here we count rough moduli at arbitrary starts.

For a fixed interval length $u\le l\le X$ and a fixed distance of its start from the reset, consider **all** potential endpoint integers $j$, whether or not they are resets. Conditional on either parity of $j$, the designated positions of the triples form a progression of step 2 and length $h=l/2+O(1)$. The odd positions for testing additions form another such progression. For each progression the number $N$ of rough positions is distributed as the count of reduced residues in $h$ consecutive integers modulo $P$. Indeed multiplication by the inverse of 2 modulo $P$ turns the progression into consecutive residues and preserves coprimality. With $j$ uniform modulo $2P$ at fixed parity the new start is uniform modulo $P$.

The mean is $\lambda=h\varphi(P)/P\gg_C l/\log^2 u$ by Mertens' product theorem. Use the even-moment theorem of [Montgomery and Vaughan](https://doi.org/10.2307/1971274), also stated in [Bloom and Kuperberg, §1.1](https://doi.org/10.1112/plms.70068). For fixed positive integer $v$,

$$
 \mathbb E[(N-\lambda)^{2v}]\ll_v \lambda+\lambda^v.
$$

A deficient interval forces one count below $2l/\log^3(2+l)\le\lambda/2$ for all sufficiently large $u$ depending on $C$. Its proportion among all candidate endpoints is $O_{v,C}((\log^2 u/u)^v)$ by the moment inequality. There are $O(X^2)$ choices of length and distance. Taking $v>3C+2$ suffices for (2).

To justify this averaging for an arbitrary period, count over a sufficiently late interval of length $\operatorname{lcm}(T,2P)$. The number of actual bad gaps satisfying (1) repeats with period $T$. The union of the necessary rough-count exceptions repeats with period $2P$. Counting that union among **all** integers bounds the bad endpoints, and division by the number of copies of $T$ gives (2). No independence of reset positions and residue counts is assumed.

## 3. From gaps to the whole period

While $q$ is even, $n$ is odd. Each hit then gives $2q\mid q'$. The even denominators form a suffix ending at the reset, so that suffix contains at most $\log_2 Q$ hits. Every run of ordinary steps without a hit has length at most $W_j$. Counting the terminal reset once,

$$
 E_j\le (1+\log_2 Q)(1+W_j).
$$

Put $K_j=2+R+\log Q+\log Q_-+W_j$. Sections 1–2 give $\sum_j K_j^a\ll_a T$ for each fixed $a>0$, by summing (2) dyadically with $C>a$. The product bound gives the claimed moments of $E_j$. For any fixed $a>0$ and $\eta>0$, Hölder with exponent $p>\max(1,1/\eta)$ gives

$$
 \sum_j K_j^a\ll_{a,\eta} M A^\eta,
 \qquad \sum_j E_j^a\ll_{a,\eta} M A^\eta .
$$

Taking $a=1$ gives the even-denominator density bound. The same estimate applies to the number of strict denominator increases, which is at most $\log_2 Q$ per gap.

## 4. A bound for a single constant denominator

Consider $L$ consecutive ordinary updates with positive slopes, $-1\le w<36$ and the same reduced denominator $q$ up to and including the last output. We prove

$$ L\ll R\exp(O(q)). \tag{3}$$

This bound has only a linear factor in $R$. It complements the [projection estimate for small offsets](../ordinary-divisor-primes/odd-part.md). The argument uses a deterministic update for the numerator and a finite check on the translates of a repeated word.

Set $b=q(w+1)$, an integer in $[0,37q)$. In the block $g\mid n$ since the denominator stays fixed. We have

$$
 b+qx=(m+R-1)n+q,\qquad
 g=\gcd(m,n,|b-q|).
$$

Indeed $g$ divides all three entries. Conversely any divisor common to them divides $qx$ and is coprime to $q$. The update has $n'=n+q$ at an addition and $n'=n/g$ at a division. In both cases $g b'+q=b+n+gq$.

Put $U=\operatorname{lcm}(1,\ldots,6q)$. Thus the next triple $(m\bmod U,n,b)$ is determined by the current one as long as the denominator stays fixed, since $n$ divides $U$. There are at most $F=222q^2U$ triples, using $1\le n<6q$.

Suppose $L\ge (B+2)F$ for $B=12Rq$. Among the first $F+1$ inputs a triple repeats with distance $1\le t\le F$. Starting at the first occurrence, at least $B$ consecutive copies of a word of length $t$ therefore occur. The distance is a multiple of $U$. Repeat the word indefinitely as a candidate, using its slopes and $b$ values and reconstructing the inputs by the displayed identity. At the same position in successive copies, the modulus increases by $t$ and the input by $tn/q$, a positive integer. The output relations continue to hold with the prescribed gcd by the slope equations, including across the boundary of the word.

It remains to check the **actual** gcd. At one position divide both the modulus and input by the prescribed $g$. They are integral linear forms in the copy number $k$, since $g\mid n$, $g\mid t$ and $q\mid t$. Any common prime $p$ of these forms divides the fixed nonzero integer

$$
 (qx-mn)/g=((R-1)n+q-b)/g ,
$$

whose absolute value is at most $B$ by $R\ge4$, $0<s<6$ and $-1\le w<36$. That common prime would occur already at copy $k\bmod p<B$, contradicting the observed copies. Thus every position of the infinite word follows the true recurrence.

This would give an all-positive-slope affine tail with stride $t$ and increments $tn/q$ strictly between 0 and $6t$. The increments are periodic and each increases by $t$ or falls by at least half. Some increment is at least $t$, since a cyclic list of positive slopes cannot consist solely of strict decreases, and an addition raises the slope by 1. The repeated tail is reached by the original orbit at the first occurrence of the repeated triple. This contradicts the proved [R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H1.lean) in the [R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.lean). Finally $\log U=O(q)$ by Chebyshev's bound, proving (3).

## 5. Most updates in sparse cycles

In each gap discard the terminal reset and all positions with even denominator. Discard also an initial $4\lceil\log_2(6Q_-+1)\rceil$ positions, or the entire gap if shorter. This suffices for $w\ge-1$ and positive slope because the starting constant is below $6Q_-$ and every four ordinary steps include a division. Discard each update that changes the denominator. The number discarded is $O(K_j+E_j)$. What is left is a union of $O(K_j)$ runs of ordinary updates, each with a fixed odd denominator through its last output.

Discard runs shorter than $A^{\varepsilon/2}+K_j^2$. The total cost of all discards over a period is

$$
 \ll \sum_j (K_j+E_j+K_j A^{\varepsilon/2}+K_j^3)
 \ll_\varepsilon M A^\varepsilon,
$$

by section 3 with $\eta=\varepsilon/2$. This method charges the lengths of the removed runs directly and permits individual gaps much longer than the mean.

Each retained run has length $L>W_j$, so it meets both count bounds. Its even gcds all divide the numerator. Also $R\le\sqrt L$, hence (3) gives $\log L\le O(q)+\frac12\log L$ with an absolute constant absorbed using $q\ge1$. Consequently $q\gg\log L\gg\varepsilon\log A$. This proves the structural conclusion.

## Scope of verification

The three files use Lean 4.33.1 with the project's Mathlib environment. The original sixteen lemmas were rechecked directly from commit ae287b95. The additional finite_lane lemma applies the translate test to the specific affine invariant. The checks used only the standard axioms propext, Classical.choice and Quot.sound, or subsets of these.

- [Density.lean](Density.lean) checks the even jump, iterated divisibility, parity alternatives, pair count and the finite moment inequality.
- [Suffix.lean](Suffix.lean) checks the covering by waits, logarithmic suffix bound and a product moment inequality.
- [Clock.lean](Clock.lean) checks the reduced gcd criterion, state update, determinant divisibility and finite verification of coprimality for linear forms.

~~~sh
lake env lean Density.lean
lake env lean Suffix.lean
lake env lean Clock.lean
~~~

The analytic estimates, the application of R1.H1, the period counting and the assembly of the result are written mathematics. These estimates allow long odd-denominator runs with repeated exact cancellation against the numerator. No contradiction for that case is proved.

[check.js](check.js) is an independent integer regression test. The arithmetic was run in V8 and yielded the following counts. The first two count qualifying triples, the next two count even jumps and exact cancellation cases (including gcd 1), and the last counts starts in the histogram comparison. The tests do not establish the asymptotic estimates.

~~~text
{"evenR":144739,"oddR":146617,"growth":722492,"cancel":5082941,"residueStarts":12780}
~~~
