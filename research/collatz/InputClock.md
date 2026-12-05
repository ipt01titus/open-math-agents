# A first-descent deadline from the digits of the start

Count one ordinary step for each tripling-and-addition or halving. Write
$C$ for the ordinary map, $T$ for the shortcut map that also halves after an
odd step, and $L=\lfloor\log_2 n\rfloor$. The orbit starts at time zero.

For every start in a decidable set of natural density one, a strict drop
below its starting value is guaranteed by time $L$. The number of actual
exceptions in the binary interval $[2^L,2^{L+1})$ is
$2^{0.96931537198\ldots L+O(\log L)}$. Both estimates below count integers.
They do not require a bound on the height of any orbit. No finite deadline
for all positive starts greater than one is obtained here.

## An exact test from the low bits

Fix $k\ge1$, write $n=r+2^k q$, with $0\le r<2^k$, and use the
$k$ shortcut steps of the representative $r$. For $k\le L$ we always have $r<n$. If the word
contains $p$ odd moves and ends at $s=T^k(r)$, then

$$
 C^{k+p}(n)=s+3^p q,\qquad
 C^{k+p}(n)<n\quad\Longleftrightarrow\quad s-r<(2^k-3^p)q .
$$

Indeed, a pair of starts initially separated by $2^k q$ has identical
shortcut parities for $k$ steps. Their difference at step $j$ is
$2^{k-j}3^{p_j}q$, where $p_j$ is the odd count in the prefix.
Thus each residue can be evaluated once for every high-bit completion.
Alternatively, low residues can be listed directly from parity words.
If $0\le i_1<\cdots<i_p<k$ are the odd positions, set
$D=\sum_{j=1}^p 2^{i_j}3^{p-j}$. Then $2^k T^k(n)=3^p n+D$. Since 3
is invertible modulo $2^k$, there is exactly one residue for the word,
$r=-\sum_j2^{i_j}3^{-j}\bmod 2^k$. The affine endpoint equation implies
the parities by successive reduction modulo two. For background on parity
vectors see [Lagarias's survey](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html).

The largest possible $D$ at fixed $k,p$ occurs for the last $p$
positions, since every summand increases with its position. Its value is
$2^{k-p}(3^p-2^p)$. Put $a=3^p,v=2^p,d=2^k$. If $a(v+1)<v(d+1)$,
then $a<d$ since $v\le a$, and $a-v<v(d-a)$. Consequently
$vD\le d(a-v)<dv(d-a)\le nv(d-a)$, proving descent. In particular
$2\cdot3^p\le 2^k$ suffices because $v+1\le2v$.

**An infinite progression with exact first time 729.** Put
$r=2\,788\,008\,987$. Its 447-step shortcut word has $p=282$ and ends
at $s=2\,710\,690\,535$. For every integer $q\ge0$, the state of
$r+2^{447}q$ after 729 ordinary steps is $s+3^{282}q<r+2^{447}q$.
Before that step the affine state has both constant and linear coefficient
at least their initial values. Lean checks all 729 prefix inequalities
and the endpoint. This proves sharpness on the entire progression.
The [earlier time 720](WaitingTimes.md) for the representative concerns
a meeting with a smaller start.

## How many starts genuinely miss the digit-length deadline?

Let $u=\log_3 2$, let $H(x)=-x\log_2 x-(1-x)\log_2(1-x)$, and let
$\gamma=1-(1-H(u))/(1+u)$. Choose any one of the following three waiting
times. Use the first strict direct drop, the first genuine witness from the
[two-odd-source table](CountCrossings.md), or its first weighted coefficient
crossing. Count a missing event as infinite waiting time. For each of these
three choices independently,

$$
 \log_2 \#\{2^L\le n<2^{L+1}:\tau(n)>L\}
       =\gamma L+O(\log L)\qquad (L\longrightarrow\infty).
$$

For the **upper bound**, choose the largest $K\ge1$ such that
$K+P\le L$, where $P=\lfloor\log_3(2^{K-1})\rfloor$. Every word
of length $K$ of weight at most $P$ gives a genuine direct drop by
$K+p\le L$. A direct drop implies a table witness, and a table witness
implies a coefficient crossing at that time, since the affine offset is
nonnegative. Each remaining word occurs exactly $2^{L-K}$ times in the
interval. The exceptional count is therefore at most
$2^{L-K}\sum_{p>P}\binom Kp$. We have $K=L/(1+u)+O(1)$ and
$P=uK+O(1)$. Because $u>1/2$, Stirling's formula and at most $K+1$
summands give log-count at most $L-K(1-H(u))+O(\log L)$. Testing this
one low-bit condition gives the asserted decidable density-one set.
Summing the upper bounds over earlier binary intervals also yields natural
density one at cutoffs other than powers of two.

For the **lower bound**, first prescribe four odd shortcut moves and impose
$n=0\pmod3$. At the initial odd state the table weight is one. Immediately
after the first tripling, the state is 1 modulo 9, so its weight is $1/3$
and its weighted coefficient is exactly one. After the next tripling and
at each later intermediate tripling of the four pairs, even the smallest
weight $2/9$ keeps the coefficient at least one. After the first three
completed pairs the next move is odd and has weight one. After the fourth
pair the ordinary coefficient is $81/16>9/2$.

Take the least $K'$ with $K'+\lceil uK'\rceil\ge L$, and prescribe
a continuation of length $K'$ and weight $p'=\lceil uK'\rceil$.
At least $\binom{K'}{p'}/K'$ different continuations have
$3^{p_j}/2^j\ge1$ at every prefix. To see this, rotate each word just after
a minimum of its partial sums $p_j\log_2 3-j$, including the empty
prefix. The total is nonnegative, so the rotation has nonnegative partial
sums, and at most $K'$ original words produce any one rotation. After
the four prescribed pairs every continuation endpoint has coefficient
at least $81/16$. An intermediate odd output has an additional factor
three from the preceding endpoint. Multiplying by any table weight
therefore keeps the coefficient at least one, up through ordinary time
$8+K'+p'\ge L$. The true state is at least its coefficient times $n$,
so there is no direct drop or table witness either.

Each good word gives a different residue modulo $2^{K'+4}$. Within
each such class in the binary interval at least
$\lfloor 2^{L-K'-4}/3\rfloor$ members are divisible by 3 for sufficiently
large $L$. Taking logarithms and using Stirling gives
$L-K'(1-H(u))-O(\log L)$. This proves the matching exponent.

Even time $2L$ can be too early for many starts. Set $h=L-6$, take
the least $p\ge0$ with $6^p\ge2^{2L}$, and use the same four initial
pairs followed by a good rotation of $h$ letters and weight $p$.
For large $L$, $p\le h$ and $3^p\ge2^h$. Each resulting residue has
four representatives in the interval, at least one divisible by 3. At time
$t=8+h+p$ the coefficient is $S=(81/16)3^p/2^h$. After any $j$
additional ordinary steps it is still at least $S/2^j$.
Consequently no weighted crossing occurs through
$t+\lfloor\log_2(2S/9)\rfloor=8+\lfloor\log_2((9/8)6^p)\rfloor\ge2L$.
This gives at least $\lceil\binom hp/h\rceil$ misses whenever the
displayed conditions hold. For $L=128,h=122,p=100$ it gives at least
7,716,297,623,879,595,069,033 distinct starts with no direct drop or table
witness through step 256. This construction does not exclude other meetings
with a smaller start via an arbitrarily long inverse path.

## A finite interval with a guarantee for every start

Roosendaal's [confirmed delay records](https://www.ericr.nl/wondrous/delrecs.html)
and [summary](https://www.ericr.nl/wondrous/) give a maximum of 2,456 ordinary
steps to reach 1 up through $R=28\,019\,077\,177\,231\,758\,495$.
For every $2\le n\le R$ this gives the input-only first-descent deadline

$$
 D(n)=2456-\lfloor\log_2(n-1)\rfloor.
$$

Put $h=\lfloor\log_2(n-1)\rfloor$. If $s$ is the time to 1, every
ordinary step satisfies $x\le2C(x)$, so $n\le2^s$ and $h<s$.
Looking back $h$ steps from 1 gives $C^{s-h}(n)\le2^h<n$.
Lean checks this backshift implication. The interval-wide bound on $s$
uses the published computation. The accompanying program independently
replays the record holder only.

## The remaining universal statement and reproduction

A deadline $d(n)$ guaranteeing a meeting with *some* smaller positive
start for every $n>1$ implies convergence by strong induction. If the
smaller start reached 1 before the meeting, its orbit is then in the
$1,4,2$ cycle and returns to 1. Conversely, if all starts converge,
their first hitting times of 1 give a computable such deadline by finite
orbit search. Lean proves the equivalence with the existence of a function. Total computability in the converse follows from termination of this search.
The counting bounds leave infinitely many actual exceptions to the specific
deadline $L$. They do not decide convergence of every exception.

Run the following commands from this directory with Lean 4.33.1 and Python 3.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out"
for mod in CollatzSwitchCore CollatzResidualWord CollatzInputClock; do
  lean -j1 -o "$out/$mod.olean" "$mod.lean" || exit 1
done
python3 input_clock.py --certificate 2788008987 447 --shells 8 12 16 20
```

Lean checks the pointwise results, the exact progression, the backshift and
the logical equivalence. The counting argument above uses the finite
parity-word bijection, rotations and Stirling's formula. Exact enumeration
gives the following independent checks. Entries count misses up through time
$L$, including the state at time zero.

| L | Weighted coefficient | Genuine table witness | Strict direct drop | Proven upper bound |
|---:|---:|---:|---:|---:|
| 8 | 22 | 22 | 32 | 128 |
| 12 | 225 | 225 | 416 | 1,488 |
| 16 | 2,432 | 2,432 | 4,096 | 24,704 |
| 20 | 30,204 | 30,204 | 57,856 | 304,640 |
