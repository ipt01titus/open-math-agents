# Shifting one prime in the A262922 recurrence

Research contribution by @ipt01titus with OpenAI Codex, 13 December 2026.

**Status.** Partial result for [Left to Solve](https://lefttosolve.com/p/oeis-a262922). This note gives necessary conditions for a counterexample, including a restriction on individual primes. The estimates are written mathematics. Seventeen supporting lemmas have local Lean checks.

## 1. Statement

Let $R\ge4$. At modulus $m$ the input is $x_m$, with $x_2$ the positive seed. For $g=\gcd(x_m,m)$ the successor is $x_m+m+R$ if $g=1$ and $x_m/g$ otherwise. Suppose the tail is affine on every residue class modulo $T$. Put

$$
 s_m=\frac{x_{m+T}-x_m}{T},\qquad
 w_m=(m+R-1)s_m-x_m,\qquad
 D=\frac T{\operatorname{rad}(T)},\qquad E=\operatorname{odd}(D).
$$

Here $\operatorname{odd}$ removes the full power of two. The reduced denominator of $s_m$ is $q_m$. A reset has $x_m=m s_m$ and returns a constant. Work in the mixed case with resets. The [proved R1.H1](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H1.lean) handles the positive-slope case.

Let $B_*$ be a sufficiently late multiple of $T$. Write $J$ for the first **positive** reset offset from $B_*$, $q_*=q_{B_*+1}$, and $Y$ for the minimum reset denominator over the period. Define

$$
 H=256\left\lceil\log_2(6RE)\right\rceil.
$$

For sufficiently large $R$, with absolute constants, the following hold.

1. $q_*\mid E$, $q_*\ge R-6$, and
   $$
    \log\gcd(J,E)\gg \log J\gg R\log\log R.
   $$
   Thus the odd repeated-prime part alone must be at least $\exp(cR\log\log R)$ for some $c>0$.
2. If $Y>2H$, **every prime divisor of $q_*$ is at most $8H$**. The condition $Y>2H$ is automatic if $2^{R-6}>12H$.
3. More precisely, if $p\mid q_*$ and $p>8H$, put $a=v_p(T)$. Among the $p-4H-1$ center residues $2H<r<p-2H$ constructed below, at least $p-4H-1-a$ have an earlier reset at a distance $j$ satisfying
   $$
   Y\le j\le 2H,\qquad 2^{\lfloor(j-1)/4\rfloor}<\frac{7jJ}{R(R-7)}.
   $$
   These have the same signed seed 1 as the original center and a different initial slope. In particular the large-prime alternative forces $\log E\gg Y$ and hence
   $$
   E\ge \exp\!\big(\exp(c'R\log\log R)\big)
   $$
   with an absolute $c'>0$. In particular $\log E\gg\min(p,Y)$ for every $p\mid q_*$.

4. Let $D_{\max}$ be the largest distance between successive resets. Uniformly, either $\log J\gg Y$ or **every** $p\mid q_*$ satisfies $p\ll\log D_{\max}$. Thus
   $$
    \log D_{\max}\gg\min(p,Y)\qquad(p\mid q_*).
   $$
   By the [maximum-gap estimate](../uniform-reset-gaps/README.md), if $L=\log T$, this yields $\min(p,Y)\ll L\log\log L/\log L$.

The first assertion combines the recent full-prime restriction in desk notes 2510971, 2511535, 2512806 and 2519252 with [the uniform power bound, note 2485839](../exceptional-paths/README.md). The comparison of many centers in assertions 2–4 is the new argument. It builds on shifted centers of @0thomas (2492645), prime windows of @zainhash and @yuanli19960805, and [synchronization](../ordinary-divisor-primes/README.md).

## 2. The ordinary prime constraint and the original center

We recall the [lane and terminal facts](../bounded-prime-count/README.md). The increment $b_m=T s_m$ is a periodic nonnegative integer. Away from resets the gcd is constant on late translates, divides both $T$ and $b_m$, and the update adds 1 to the slope or divides it by the gcd. The denominator divides $T$ and increases by divisibility until a reset, where it divides the reset modulus. The reset output is the reduced numerator of the slope. At least one of any four ordinary updates divides. Starting at zero slope after a reset gives $s<6$ and $w-5s<6$, hence $w<36$. The updates of $w$ are $w+s$ and $(w+s)/g$.

In the last $R-6$ steps before a reset all updates divide. In particular $6Y\ge2^{R-6}$. We use the stronger [terminal product bound, section 5](../uniform-reset-gaps/README.md), namely $\log Y\gg R\log\log R$ as $R$ grows. It follows by bounding the product of divisors below by the product of the least prime factors throughout this interval.

For a prime $\ell\mid T$, call a denominator full at $\ell$ if $v_\ell(q_m)=v_\ell(T)$, equivalently $\ell\nmid b_m$. No ordinary multiple of $\ell$ can have a full denominator. Otherwise translating by $kT$ would bring $x_m+k b_m$ to zero modulo $\ell$, contradicting that the constant gcd divides $b_m$. Once full, a denominator stays full up to the reset. A transition to full at $\ell$ must divide by a multiple of $\ell$, and therefore occurs at a multiple of $\ell$. These facts are the basis of the full-prime rule.

At the original center every reset at a nonzero offset $i$ has denominator dividing $|i|$. Hence all offsets $0<|i|<Y$ are ordinary. The previous reset at $-K$ returns at most $6K$, so discounting by one halving per four ordinary steps gives $w_{B_*-1}>-1$ for large $R$. The update at $-1$ adds since its gcd divides $T$ and $B_*-1$. Thus $s_{B_*}\ge1$. For the signed projection $y_i=x_{B_*+i}-B_*s_{B_*+i}$ we obtain

$$
 y_0=y_{-1}+R-1>R-7,\qquad
 y_0=(R-1)s_{B_*}-w_{B_*}<6R.
$$

In particular the center is ordinary. Its gcd is $y_0$, so $y_1=1$. Indeed the gcd divides $y_0$ by subtracting an integer multiple of the increment. Conversely a translate to a center divisible by $T y_0$ forces divisibility by $y_0$. The same argument gives $g_i=\gcd(|y_i|,|i|)$ at all nonzero ordinary offsets, by taking a translate divisible by $T$ times the proposed common divisor. Also $s_{B_*+1}=s_{B_*}/y_0$ and $w_{B_*+1}>0$. For a sharper estimate put $t=s_{B_*-1}$. Then $s_{B_*}=t+1$ and $-1<w_{B_*}=w_{B_*-1}+t<6(t+1)$. Therefore

$$
 R-7<\frac{1}{s_{B_*+1}}=\frac{y_0}{t+1}=R-1-\frac{w_{B_*}}{t+1}<R.
$$

For $s_{B_*+1}=n/q_*$ in lowest terms this means $0<Rn-q_*<7n$, so $q_*\ge R-6$. This estimate uses the potential one step earlier than the coarse bound $w<36$.

For $1\le i\le\lfloor J/2\rfloor$ no denominator can be full at any $\ell\mid T$. Indeed it was not full at zero. If the transition occurred at zero then $\ell\le g_0<6R$ and the next multiple at $\ell<J$ would be ordinary. If the transition occurred at $k$ with $1\le k<i$, then $\ell\mid k$ so $k+\ell\le2k<J$, again impossible. Thus $q_{B_*+i}\mid D$. The prime argument in section 4 below gives oddness here, proving divisibility by $E$.

Every such denominator also divides $J$ by transport to the reset. Put $V=\gcd(J,E)$ and split this half interval into blocks of constant denominator. There are at most $1+\log_2 V$ of them. Slopes are positive and $0<w<36$ throughout. By [the uniform power bound](../exceptional-paths/README.md) a block of denominator $q$ costs at most $\exp(O(R+\log(2q)))$ positions, allowing one boundary step. Consequently

$$
 \log J\ll R+\log(2V).
$$

Since $J\ge Y$ and $\log Y\gg R\log\log R$, the linear term is absorbed as $R$ grows. This proves assertion 1, using only the unshifted part of section 4.

## 3. Centers that avoid one prime

Suppose $p\mid q_*$ and $p>8H$. It follows from assertion 1 that $p\mid E$, that $p>6R$ for large $R$, and that $p\mid J$. Write $a=v_p(T)\ge2$, $T'=T/p^a$ and $P=p^a$. In particular $P\le E^2$ since $p^{a-1}\mid E$.

For each integer $2H<r<p-2H$, choose a late $B$ divisible by $T'$ with $B\equiv r\bmod p$. These are $p-4H-1$ distinct residues modulo $p$. No $B+i$ with $|i|\le 2H$ is divisible by $p$. In this section write $s_i,q_i,w_i$ for the data at $B+i$, and $y_i=x_{B+i}-B s_i$. Each $y_i$ has denominator a power of $p$ dividing $P$, since $q_i\mid T$. A reset at nonzero offset $i$ has denominator dividing $P|i|$ by $q_i\mid B+i,T$ and $T'\mid B$. For $0<|i|\le 2H$ it divides $|i|$ itself.

At offset $-1$ a reset is impossible. The gcd is 1, because it divides $T$ and the modulus is coprime to $T$. For the last reset at offset $-K<0$, if $K\le2H$ its output is below $6K$ and $K\ge Y$. If $K>2H$ the output is below $6PK$. In either case discounting gives $w_{-1}>-1$. In the second case use
$6E^2K\,2^{-\lfloor(K-2)/4\rfloor}<1$
by the choice of $H$ for large $R$. As before $s_0\ge1$, $R-7<y_0<6R$, and zero is ordinary.

Write $y_0=u/p^b$ in lowest terms, $0\le b\le a$. The numerator is prime to $p$ even when $b=0$ because $p>6R$. We claim that

$$
 g_0=u,\qquad y_1=1/p^b,\qquad g_0<6RP .
$$

In fact $g_0$ is prime to $p$ and divides both $T$ and the increment at zero. Therefore it divides $P x_B-P B s_0=P y_0$ since $P B/T=B/T'$ is integral. Conversely we can translate $B$ by a multiple of $T$ so the new center is divisible by $T'u$, because $(u,p)=1$. At that center $P x_B=P y_0+P B s_0$ is divisible by $u$, forcing $u$ into the fixed gcd. This proves the claim, since $u>1$ so the step divides. Also $w_1>0$ as $w_0>-1$ and $s_0\ge1$.

For $1\le i\le H$ before the first positive reset, if $y_i=z_i/p^b$ then

$$
 g_i=\gcd(|z_i|,i),\qquad
 z_{i+1}=\begin{cases}
 z_i+p^b(i+R)&g_i=1,\\
 z_i/g_i&g_i>1.
 \end{cases}
$$

Indeed $p\nmid B+i$ so $g_i$ is prime to $p$ and divides $T'$, hence divides $i$. As at zero it divides $P y_i$, thus $z_i$. Conversely any common divisor of $z_i,i$ is prime to $p$ since $i<p$. Translate $B$ to a multiple of $T'$ times that divisor to force it into the gcd. Thus a single integer $b$ specifies the whole observed ordinary word in this window.

## 4. Excluding even denominators in the first half

This proof applies to both types of center. Write $F$ for the positive distance to the next reset, either $J$ or the corresponding distance for $B$. In both cases $F\ge\min(Y,2H)$ and $R=o(F)$ as $R$ grows. For the original center use $F\ge Y$ directly, independently of $E$ and $H$. The dyadic part of the final denominator divides $F$, since the center contains the full power of 2 of $T$. Slopes are positive and $0<w_i<36$ from offset 1 through $F$.

For $1\le i<F$, the integer
$$
 z=(B+F)s_i-x_{B+i}=(F-i-R+1)s_i+w_i
$$
is divisible by $g_i$ because the successor denominator divides $B+F$ and a division has successor slope $s_i/g_i$. Here $B$ also denotes the original center when treating that case. In the interval $0.94F<i<0.97F$ we have $0<z<0.36F+36$.

Take $i=\lambda\ell$ with $\ell$ prime in this interval after scaling, where $\lambda=1$ for even $R$ and $\lambda=2$ for odd $R$. At the shifted center exclude $p\mid B+i$. There are $\gg F/\log F$ remaining primes uniformly. Indeed the [prime number theorem](https://dlmf.nist.gov/27.2.E3) gives the initial count. If $p>\sqrt F$, at most $1+\sqrt F$ positions are excluded. Otherwise the excluded primes lie in one nonzero residue class modulo $p$, and the [Brun–Titchmarsh inequality, Lemma 11.1](https://math.dartmouth.edu/~carlp/aks240817.pdf#page=36) bounds their number by $4F/((p-1)\log F)$, negligible as $p>8H$ grows.

At these indices $g_i\mid i$, since $g_i\mid T$, the center is divisible by $T'$ and the modulus avoids $p$ in the shifted case. For the original center use $T\mid B$. No such $g_i$ can be divisible by $\ell$ because $z<\ell$.

- For even $R$ the odd index $i=\ell$ therefore adds, forcing an even gcd at $i-1$ or $i+1$. Otherwise the input at the left even modulus is odd, stays odd in that update, then becomes even at the addition.
- For odd $R$ an even gcd occurs at $i=2\ell$ or $i+2$. If the former gcd is odd it must be 1. The odd input there becomes even and the intervening odd-modulus update preserves parity.

Each even gcd accounts for at most two tested primes. If any denominator were even by $\lfloor 2F/3\rfloor$, each such even gcd would at least double its dyadic part because the reduced numerator is odd. That permits at most $\log_2 F$ hits, a contradiction. This proves the required oddness through $\lfloor 2F/3\rfloor$, in particular through $H+1$ for a long shifted center, and at zero by ordinary denominator transport.

## 5. Synchronization with a common final scale

Call a shifted center long if $F>2H$. At every long center we have
$$
 q_{H+1}\mid E\,p\,g_0,\qquad q_{H+1}\le6R E^4=:Z .
$$

To prove the divisibility take an odd prime $\ell\ne p$ of $T$. If $\ell\le H$, a multiple of $\ell$ lies at some offset from $H+1$ to $2H$. These are ordinary, so the denominator at $H+1$ cannot be full there. If $\ell>H$, the denominator is not full at zero since $\ell\mid B$. None of the offsets 1 through $H$ is a multiple of $\ell$, so a full power can first enter only at zero, requiring $\ell\mid g_0$. Thus the odd repeated part $E$ pays for all powers except perhaps one extra copy of $p$ and one copy of each such $\ell\mid g_0$. There is no dyadic factor by section 4. The size bound follows from $p\le E$, $g_0<6RP$ and $P\le E^2$. The original center has $J\ge p>8H$ and its denominator at $H+1$ divides $E$.

Two long centers with the same $b$ share their first $H$ positive updates. This includes the original center when $b=0$. Their initial slopes coincide. Indeed multiply both slope trajectories by the product of their two **final** denominators at $H+1$. This makes every slope integral by transport. The initial scaled difference is smaller than $6Z^2$ in absolute value, yet divisible by the common divisor product, at least $2^{H/4}>6Z^2$. Thus it vanishes.

The case $b=0$ is impossible for a long shifted center. It would give the original initial slope with denominator divisible by $p$, whereas $x_{B+1}=1+B s_1$ is integral and $p\nmid B$. For each $1\le b\le a$, the relation
$$
 x_{B+1}=\frac1{p^b}+B s_1
$$
forces $p$ into the denominator of $s_1$. Two centers with this $b$ have the same $s_1$ and their difference times $s_1$ is integral. Hence they have the same residue modulo $p$. There are at most $a$ long shifted centers. Since $a\le1+\log_2 E$ and $p>8H$, at least one of the selected centers is short. If $Y>2H$ that is impossible.

## 6. What short centers require

For each short center let $j=F\le2H$. The terminal denominator divides $j$ and is prime to $p$, so the same holds at offset 1. Necessarily $b=0$ and the signed seed is 1. The original and shifted initial slopes are distinct since only the original denominator contains $p$. The ordinary words agree up to $j-1$, by the same projection rule, which is valid all the way up to $2H$.

At $j$ the two denominators divide $J$ and $j$ respectively. Their slopes still differ, now by at least $1/(jJ)$. Multiplying by the common product of divisors gives the initial difference. Both initial slopes lie in $(1/R,1/(R-7))$ by the preceding-addition argument of section 2, since $b=0$. Hence

$$
 2^{\lfloor(j-1)/4\rfloor}<\frac{7jJ}{R(R-7)} .
$$

This also gives a direct search test. Start at signed value 1 at index 1 with $G=1,A=0$. At each ordinary projected addition replace $A$ by $A+G$, and at each division multiply $G$ by the divisor. Just before $j$, the shifted initial slope must be exactly $G y_j/j-A$ by $G s_j=s_1+A$ and $y_j=j s_j$. In particular the integer $c=G y_j-jA$ must satisfy

$$
 c>0,\qquad 0<Rc-j<7c,\qquad \frac{j}{\gcd(j,c)}\mid E.
$$

For the last claim at a short center, the initial denominator is odd by section 4 and prime to $p$. At any other prime it was not full at zero. Becoming full at zero would force the prime to divide $g_0=y_0<6R$, and a subsequent ordinary multiple before $j\ge Y$ rules this out. These conditions also apply at the original $J$. They are necessary only. A candidate from this test need not yield an actual cycle.

As $j\ge Y$ and $j<J$, we get $\log J\gg Y$. Section 2 gives $\log E\gg\log J$, as claimed. A first denominator built from primes of size $O(\log E)$ remains possible. Larger primes would require a very large $E$ and earlier reset candidates. No contradiction in either remaining case is asserted.

## 7. A gap bound independent of the prime exponent

Here we remove the threshold involving $E$ by using **all** lifts of a center residue and counting the ones with a large preceding reset output. Take any $p\mid q_*$ with $p>16R$ and now set

$$
 h=\lfloor p/16\rfloor,\qquad X=2^{h/16},\qquad
 P=p^{v_p(T)},\qquad T'=T/P .
$$

Choose one sufficiently late $B$ for each residue modulo $P$, always with $T'\mid B$. We prove that if $J\le X$, more than half of these $P$ centers have either an earlier reset obeying the separation inequality of section 6 with $Y\le j\le2h$, or a positive reset distance $F>X$. All bounds are for sufficiently large $R$.

**Discarded centers.** Requiring $2h<B\bmod p<p-2h$ costs a fraction $(4h+1)/p$. There are no multiples of $p$ within $2h$ of each retained center. We next discard the centers with $w_{-1}\le-1$. If the last strictly preceding reset was at $-K$ with $K\le2h$, its denominator divides $K$ and $K\ge Y$, so discounting as before prevents this case. If $K>2h$ and $p^e$ is the exact $p$-part of that reset denominator, its output is below $6Kp^e$. Thus a bad history needs

$$
 p^e\ge \frac{2^{\lfloor(K-2)/4\rfloor}}{6K},\qquad B\equiv K\pmod{p^e}.
$$

For each fixed $K$ all admissible congruences are nested. The weakest possible one costs a proportion at most $6K\,2^{-\lfloor(K-2)/4\rfloor}$ of all lifts. If even $P$ is too small the cost is zero. Summing over $K>2h$ gives $o(1)$ uniformly in $v_p(T)$. Thus section 3 applies on the surviving centers with radius $2h$, including the exact projected word up to any reset in that window.

**Scale by the seed denominator.** Consider just the survivors with $2h<F\le X$. For fixed $b$ put $d=p^b$. The scaled slopes $d s_i$ have a common update word on $1,\ldots,h$, with increment $d$ at additions. Their initial values are $d s_1=s_0/y_0\in(1/R,1/(R-7))$ by section 2. At $h+1$ we have

$$
 B(d s_{h+1})\in\mathbb Z,\qquad (B+F)(d s_{h+1})\in\mathbb Z.
$$

The first follows from the projected integer $d y_{h+1}$ and the second by denominator transport. Hence the denominator of the final scaled slope divides $F$, independently of $d$. Two such trajectories with the same $b$ must agree in their initial scaled slopes by synchronization, since $2^{\lfloor h/4\rfloor}>6X^2$. If $J\le X$, the original center also enters this comparison at $b=0$ since $J\ge p$. It rules out that value of $b$ for these shifted centers.

**Count the remaining lifts.** For $b>0$, two such shifts $B,C$ with the same $b$ have the same $s_1=n/q$ in lowest terms. The integrality of $1/d+B s_1$ gives $d\mid q$, and subtracting the two identities gives $q\mid B-C$. So each $b$ allows just one class modulo $p^b$, costing a fraction at most $p^{-b}$. Summing over $b=1,\ldots,v_p(T)$ costs less than $1/(p-1)$. This argument avoids an error term growing with the exponent of $p$ in $T$.

The three discarded fractions sum to less than $1/2$. Every remaining center either has $F>X$ or has $F\le2h$. In the latter case section 6 applies since $2h<p\le J$, giving $\log J\gg Y$. Only the slope comparison and separation are needed here. In the former case $\log D_{\max}\gg p$. The latter bound also holds if $J>X$ at the outset. Primes $p\le16R$ satisfy it directly since $D_{\max}\ge J\ge Y$. This proves assertion 4.

## 8. Checks and limits

[Shift.lean](Shift.lean) checks the ordinary prime restriction, propagation, synchronization, divisibility and residue comparison. Its synchronization identity also appears in our earlier [Adaptive.lean](../uniform-reset-gaps/Adaptive.lean). The residue lemma works with a composite modulus as well, by taking its modulus equal to the seed denominator. [Compare.lean](Compare.lean) checks the alignment identity, a separation lemma, product growth, a residue window, the inverse-slope bounds, the scaled final denominator implication and the geometric count. See the [local audit](audit.txt). The transfer from the original sequence, the asymptotic estimates and the assembly are written arguments.

[check_shifts.py](check_shifts.py) compares integer and rational updates and checks the separation test on finite samples. For $8\le R\le512$ the necessary inverse-slope window has no candidate at $1\le j\le1024$. This finite observation leaves later offsets unrestricted. To reproduce with the project's pinned Lean and Mathlib environment and Python 3.9 or later, run

~~~sh
lake env lean Shift.lean
lake env lean Compare.lean
python3 check_shifts.py
~~~

The open issue is to rule out mixed affine tails with arbitrarily large odd repeated-prime part and many resets. The estimates still permit a first denominator supported on small primes with large exponents. No proof of the full conjecture is claimed.
