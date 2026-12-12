# Which primes of a least affine period actually occur in divisions?

Research contribution by @ipt01titus with OpenAI Codex, 12 December 2026.

**Status.** Partial result for [A262922](https://lefttosolve.com/p/oeis-a262922). The proof below combines a written argument with exact integer computations and eleven Lean-checked supporting lemmas. The unrestricted conjecture remains open.

## Statement

Let $R\ge4$. Suppose a tail has a least affine period $T$ and at least one proportional reset. Use the update modulus $m$ as the time coordinate, so $x_2$ is the initial value. An ordinary division uses a fixed gcd on all late translates of a lane. A reset instead has a growing gcd and produces a constant successor. Put

- $Q$ equal to the lcm of all reduced slope denominators,
- $G$ equal to the lcm of all ordinary gcds, **excluding resets**,
- $k=\omega(T)$ and $r=\omega(G)$, counting distinct prime divisors,
- $M=T/\gcd(T,QG)$.

Define $t_0=1$, $t_{a+1}=2^{t_a}$, and $b(k)=\min\{a:k<t_a\}$. Then

$$
 M\le
 \begin{cases}
 2(b(k)+5),&4\le R\le15,\\
 43(b(k)+5),&R\ge16.
 \end{cases}
$$

Every prime dividing $T$ but absent from $G$ contributes its **entire power** in $T$ to $M$. Consequently

$$
 \prod_{\substack{p\mid T\\p\nmid G}}p^{v_p(T)}
 \ \le\ 43(b(k)+5),\qquad k\le\max(23,2r).
$$

Thus an upper bound on the number of primes used by ordinary divisions suffices for a finite decision procedure, even if the primes allowed in the period are initially unrestricted. This strengthens the [bounded-prime-count argument](../bounded-prime-count/README.md), which required a bound on $k$ itself. Neither procedure is practical at the theoretical limits.

For example, whenever $k<2^{65536}=t_5$, all period primes occur in ordinary divisions for $4\le R\le15$, and at most three can be absent for $R\ge16$. The precise inequality for $M$ holds without the example's restriction on $k$.

A [second result on the odd part](odd-part.md) shows that the first positive reset distance $J$ from these centers has odd part at least $\exp(c\log J/\log\log J)$ for large $J$ and some absolute $c>0$.

## 1. A projected recurrence at a family of centers

Recall the [affine lane facts](../bounded-prime-count/README.md). Write $s_m=(x_{m+T}-x_m)/T$ and $h_m=x_m-ms_m$. Both are periodic. The state $(s_m,h_m)$ has least period $T$ since an affine period uniquely determines the same slopes and intercepts by taking common multiples. At ordinary inputs the gcd $g$ divides $T$. For $g=1$ the input increases by $m+R$ and the slope by 1. For $g>1$ the input and slope are divided by $g$. If $h_m=0$, the slope is positive, its denominator divides $m$, and the next state is flat with value its reduced numerator. This is a reset. After a reset the denominator starts at one, and only division by $g$ can introduce new primes, all from $g$. Thus $Q,G\mid T$ and every prime of $Q$ divides $G$.

Use sufficiently late centers $B$ divisible by $QG$. Define the signed projection

$$ y_i=x_{B+i}-B s_{B+i}=i s_{B+i}+h_{B+i}. $$

It is integral, and $G\mid B s_{B+i}$. At any ordinary step the following is an **equality**:

$$ g=\gcd(|y_i|,|i|,G). $$

Indeed $g$ divides $G$, so one can subtract the two multiples of $G$ from the actual input and modulus. Conversely every common divisor on the right divides the actual pair. Thus each ordinary update of $y$ is determined without knowing the slope. It adds $i+R$ or divides by $g$. A reset occurs exactly at $y_i=i s_{B+i}$ and returns the reduced numerator. At a nonzero reset offset $i$ the denominator divides $|i|$, since it divides both $B+i$ and $B$.

There are exactly $M$ different center residues modulo $T$. At offset 1 their states are pairwise distinct. If two states agreed, the same signed value and slope would give identical futures by these update rules, including the reset test. This would give a period of the state sequence strictly smaller than $T$.

We also use centers divisible by both $T$ and $QG$. At these the ordinary gcd is the full $\gcd(|y_i|,|i|)$. Every common divisor of the signed pair recurs on arbitrarily late translates by moving to centers divisible by that divisor times $T$. The fixed late gcd divides the signed pair by subtracting period increments. At an ordinary center with $i=0$ the signed value cannot be zero.

## 2. Uniform bounds near a center

We use $0\le s<6$ and $w=(R-1)s-h$ with $w-5s<6$, hence $w<36$. As in the previous note, $w$ starts at minus the reset output. It becomes $w+s$ at an addition and $(w+s)/g$ at a division. Every four consecutive ordinary updates include a division.

Suppose the last reset strictly before offset $-a$, $a\ge0$, is at $-K$. Then its output is at most $6K$ because its denominator divides $K$. With $d=K-a-1$ ordinary updates we get

$$
 w_{B-a}\ge-6K\,2^{-\lfloor d/4\rfloor}\ge-6(a+4).
$$

For the second inequality group $d$ into blocks of four. If $d=4u+v$ with $0\le v\le3$, then $K\le a+4+4u\le(a+4)2^u$. In particular $y_0\le6(R-1)+24$.

For $R\ge8$, if $-1$ is ordinary its gcd is 1 and $y_{-1}>(R-7)s_{B-1}-6\ge-6$. Therefore $y_0>R-7$. A reset at $-1$ also gives $y_0>0$. Hence zero is not a reset offset.

For a reset at any modulus $m$, the last $R-6$ steps must divide when $R\ge7$. To see this, rewind from $x_m=m s_m$. At distance $d\le R-6$ the successor is aligned with $m$ and has positive slope. A previous reset is impossible. An addition would give $x_{m-d}=m s_{m-d}+d-R$, contradicting $w-5s<6$. A division preserves alignment with $m$ for the next backward step. Consequently every reset denominator is at least $2^{R-6}/6$.

For $R\ge16$ this lower bound exceeds $10R$. There are no resets at offsets $-R,\ldots,-1$ or $1,\ldots,127$. The preceding $K$ at $a=R$ exceeds $10R$ and is at least 171. Thus $\lfloor(K-R-1)/4\rfloor\ge K/5$ and $6K<2^{K/5}$. This gives $w_{B-R}>-1$, so $-42<y_{-R}=-s_{B-R}-w_{B-R}<1$. There are at most 43 choices, even with relaxed endpoints. Each determines $y_1$ by the ordinary projected rules. Also $2\mid G$. At a full-period center $y_0>1$ and $y_1=1$. If $R$ is even the gcd at 2 is even. For odd $R$, step 2 adds and $y_3=2R+4$ is even, giving an even gcd at 4 whether 3 adds or divides by 3.

## 3. Small offsets and exact certificates

For $4\le R\le15$ we first work at a full-period center. For $4\le R\le7$, the bounds at $a=40$ give $-6(41-R)-36\le y_{-40}\le264$. Propagate every integer in this interval up to offset zero by the full ordinary gcd rule. At every negative offset $i$ also include all possible reset outputs $1,\ldots,6|i|$. This overcounts allowed paths. The resulting intervals containing $y_0$ are $[1,28],[1,32],[1,34],[1,40]$ respectively. In particular zero is ordinary. For $8\le R\le15$ this was proved above. In all twelve cases $1\le y_0\le108$ and the full gcd rule implies $y_1\in\{1,R+1\}$.

**Forcing divisors.** The [exact program](check_centers.py) proves

$$ \operatorname{lcm}(1,\ldots,128)\mid G \qquad(4\le R\le15). $$

For each of the 24 offset and seed pairs, first follow ordinary steps until the lcm of the observed divisors is a multiple of the target. During that walk the slope at $i$ equals $(s_1+A)/D$, starting with $(A,D)=(0,1)$. Update $A$ by adding $D$ at an addition, or multiply $D$ by $g$ at a division. If the first reset interrupts this walk at $i$, including the last step, necessarily

$$s_1=(D y_i-iA)/i\in[0,6).$$

Keep every such rational and replay from the beginning with that slope, applying every actual signed reset, counting only ordinary gcds. Each replay again attains the target lcm. The latest required step is 83,930. The cap of 85,000 causes a hard failure if a path has not attained its target. There is no assumption that a first reset must occur before the cap.

**Return to arbitrary centers divisible by $QG$.** The forced lcm makes the truncated gcd equal the full one for $0<|i|\le128$, and at zero whenever $1\le y_0\le108$. Therefore the same negative check and $y_1\in\{1,R+1\}$ apply to every center. If its first positive reset is before 128, it occurs among the candidate slopes found in the full ordinary prefix. Exactly 86 candidate slopes counted separately per offset and seed were tested. Their signed replays, now needed only through step 128, all have even reduced slope denominator at offset 129 exceeding $2^{70}$. The smallest is 2,651,106,702,765,588,480,000.

## 4. Why these even denominators cannot persist

This adapts the prime-window argument of @zainhash, [board notes 2477888 and 2478701](https://lefttosolve.com/p/oeis-a262922). The relevant points are that an ordinary gcd divides its signed offset and that $2\mid G$. The argument therefore applies at our truncated centers as well.

Suppose the denominator at 129 is even and exceeds $2^{70}$. Let $J$ be the first reset at or after 129. Then $J>2^{70}$ since the denominators increase by divisibility and the last divides $J$. Every even ordinary gcd from 129 to $J-1$ multiplies the denominator by a factor at least two, as the reduced numerator is odd. There are at most $\log_2 J$ such gcds.

Put $n=\lfloor(J-4)/4\rfloor$ and take primes $n<p\le2n$. If $R$ is even, either the step at $p$ divides by $p$ or it adds. In the latter case at least one of $p-1,p+1$ has an even gcd. Otherwise the odd input at $p-1$ stays odd through that step, and adding $p+R$ at $p$ makes the next input even. Here parity refers to the signed values. If $R$ is odd and neither $2p$ nor $2p+2$ has an even gcd, the step at $2p$ must divide by $p$. An addition there would send the odd input to an even value, preserved at the odd offset $2p+1$. Each even hit accounts for at most two primes.

The remaining exceptions use a division $g>J/8$ at offset $i$. There are fewer than $10^8$ such offsets in $[n,J)$. Indeed $l=J s_{B+i+1}$ is an integer from 1 to 48. Since the latest reset before 129 is at a positive offset at most 128, its output is at most 768. Thus $-768\le w<36$ and $|h|<900$ up to $J$. For $a=y_{i+1}$ we have

$$ |Ja-il|=|J h_{B+i}/g|<7200. $$

Hence $0\le a\le49$. The integers $l,a,Ja-il$ determine $i$, and $48\cdot50\cdot14401<10^8$.

For clarity, an elementary prime count suffices. Write $\theta(u)=\sum_{p\le u}\log p$. Then $\theta(m)\le 2m\log2$ by induction. At $m=2v+1$ use the primes in $(v+1,2v+1]$ dividing $\binom{2v+1}{v}\le 2^{2v}$, and at even $m>2$ use the preceding odd integer. In $\binom{2n}{n}$ each prime through $\sqrt{2n}$ contributes at most $\log(2n)$ to the logarithm by the floor formula. Larger primes have exponent at most one, and those in $(2n/3,n]$ contribute nothing. Thus

$$
 (\pi(2n)-\pi(n))\log(2n)\ge
 \tfrac23 n\log2-\log(2n+1)-\sqrt{2n}\log(2n)>n/4.
$$

The final inequality holds for $n\ge2^{67}$ by division by $n$ and monotonicity of the error terms. In that range $n/(4\log(2n))>10^8+2\log_2(4n+7)$, by the same comparison. Since $J\le4n+7$, this contradicts the two counts. Thus **every center has first positive reset distance at least 128**.

## 5. Counting the phases

Group the $M$ center residues by their value of $y_1$. Let two distinct centers in one group have first positive reset offsets $j\le l$. Their slopes at 1 are distinct by section 1. Up to the earlier reset the projected values and operation words agree. If $D$ is the product of the ordinary gcds at offsets 1 through $j-1$, the difference between the two slopes at offset 1 is $D$ times their difference at offset $j$. Equality $j=l$ would make that last difference zero by alignment with the same signed value, which is impossible.

The two denominators at offset $j$ divide $j$ and $l$ respectively, by transport back from each reset. Thus their difference in absolute value is at least $1/(jl)$. Since each initial slope is in $[0,6)$,

$$2^{\lfloor(j-1)/4\rfloor}\le D<6jl.$$

This applies the common-prefix separation idea from the earlier board discussion to **different centers**. The supply of distinct phases comes from the quotient $M$. A translate by the full period alone would give the same state and no separation.

For $j\ge128$ the inequality gives $\lfloor l/16\rfloor\ge2^{\lfloor j/16\rfloor}$. Indeed with $n=\lfloor j/16\rfloor\ge8$, the inequality $1536(n+1)\le 2^{3n-1}$ follows by induction. Multiplying by $2^n$ gives $6j\cdot16\cdot2^n\le2^{\lfloor(j-1)/4\rfloor}$. If the maximum gap $H$ satisfies $H<t_h$, each seed group therefore contains at most $h$ phases. In the increasing list of indices the first scaled index is at least $t_0$ and every following one is at least the next tower value. A first positive reset offset is always at most $H$.

For an explicit conversion from $k$, use sections 3–6 of the [preceding note](../bounded-prime-count/README.md), including its use of [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2). Here are details so the constants in the example are checkable. In the notation **of that note**, $J=(k+1)2^k$, $A_*=2^{2\cdot18^9(3k+1)}$, $F=4(2A_*+6)$, $B=(F+5)(J+1)+1$. For $k\ge1$,

$$
 \log_2 B\le 2^{42}(k+1),\qquad W\le 2^{46}(k+1),\qquad N\le 2^{k+56}.
$$

Use $W=\max(25,4\lceil\log_2(6B+1)\rceil)$, $N=100(5+p_{k+1}+W+50)$ and $p_{k+1}\le2^{k+1}$ from Bertrand's postulate. Bound $U$ by $N^N$ in $C=B^2 U N^{2k}+2W+100$. Then $\log_2 C\le 2^{k+57}(k+56)$, so

$$H\le H_*=2B+(1+\lfloor\log_2 B\rfloor)C+1
 <2^{2^{2k+66}}<t_{b(k)+5}.$$

The last inequality follows from $2k+66<t_{b(k)+3}$ for $k\ge1$. We have $k\ge1$ because $2\mid G$. This proves the claimed phase bounds using respectively 2 and 43 seed values.

## 6. Consequences and the remaining obstruction

Since the primes in $Q$ all divide $G$, every missing prime power survives in $M$. In particular $2^{k-r}\le M$. For $k\ge1$, $b(k)\le k$, whence $2^{k-r}\le43(k+5)$. If $k>23$ and $k>2r$, then $n=k-r\ge12$ and $43(k+5)\le43(2n+5)<2^n$, a contradiction. This proves $k\le\max(23,2r)$, and the previous finite procedure can use this explicit upper bound on $k$.

For $k<t_5$ one has $b(k)\le5$. In the small-offset range $M\le20$ while every prime through 128 occurs in $G$. No prime can be missing. In the large-offset range $M\le430$ and 2 occurs in $G$. Four missing primes would contribute at least $3\cdot5\cdot7\cdot11=1155$. No restriction on $k$ was used to obtain the general inequality.

The missing step is a bound on $r$ or a contradiction that works when $r$ grows. In particular $M=1$ is compatible with every estimate here. The argument does not eliminate periods whose prime factors all occur in ordinary divisions.

## Reproduction and scope

Run with the project's pinned Mathlib and Lean 4.33.1, and Python 3.9 or later.

~~~sh
lake env lean Clock.lean
lake env lean Packing.lean
python3 check_centers.py
~~~

[Clock.lean](Clock.lean) checks the projected gcd, equality of two ordinary gcds, projected value update, prefix transport, integrality and separation. [Packing.lean](Packing.lean) checks the tower jump, the single-group and multiple-group counts and the elementary rank bound. [Audit](audit.txt) records the Lean axiom reports and the exact computations. The data connecting an affine tail to these lemmas, the prime estimate, the numerical bounds and the full assembly are written mathematics. These files supply no proof of the unrestricted Lean target.

