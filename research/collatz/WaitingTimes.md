# When does the first weighted crossing occur?

Use ordinary Collatz time. Each odd move costs one step and each halving
costs one step. At time t let y be the current state and p,e the numbers of
odd moves and halvings so far. The [previous weight table](CountCrossings.md)
assigns (a,b) to y. Write τ(n) for the first t≥0 with a·3^p<b·2^e, and
allow τ=∞. A genuine witness consists of ay<bn. Its source is floor(ay/b)
and reaches y in at most two odd operations. All deadlines here refer to
this particular test. Other routes to a smaller orbit can meet earlier.

## Sharp finite deadlines, with infinite progressions attaining them

| Inclusive range of starts n≥2 | Maximum τ | Least n attaining it | Odd moves | Halvings | State at first crossing | Smaller source |
|---|---:|---:|---:|---:|---:|---:|
| through 1,000,000 | 284 | 667,375 | 110 | 174 | 848,188 | 282,729 |
| through 100,000,000 | 612 | 63,728,127 | 237 | 375 | 99,042,178 | 33,014,059 |
| through 4,294,967,296 | 720 | 2,788,008,987 | 279 | 441 | 6,425,340,526 | 2,141,780,175 |

In all three record cases the smaller source reaches the meeting value in
one odd step. The [table of 314 residual starts](waiting_residuals.csv)
gives the individual times and sources for the previously reported sample.

The full interval through 2^32 is covered by 33,847,014 disjoint progression
leaves. The checker represents start and current state as n+ui and y+vi.
Both increments start at nine. Whenever v is odd a parity split doubles u,v,
fixing the row modulo 18 on each nonsingleton branch. All successive increments
at a nonsingleton remain multiples of nine. Exact integer thresholds determine
the first count crossing. Strict witness inequalities at the two endpoints
of each leaf imply the inequality throughout. All 4,294,967,295 starts are
counted. On the smaller 100,000,000 box an independent Python implementation
of the progression replay also gives 1,255,919 leaves and the maximum 612.

**Lift of an individual clock.** If the first crossing of n occurs at t with
e halvings, every positive N=n+18·2^e q in that residue class has the same
first time. A genuine witness for n at that time gives a genuine witness for
every q≥0. Indeed at each earlier clock i the total shift is divisible by
18·2^(E_i). The shifted orbit has the same parities and weights there. At
the terminal clock the difference of the two states is 18·3^p q. The change
in ay−bn is 18q(a·3^p−b·2^e)≤0. Lean checks the general lift, and by exact
replay checks the record clocks and their infinite progressions.

## Deadlines for the starts still waiting after time 129

The fixed observation includes times 0 through 129. The following entries
are the **least** ordinary times at which the indicated lower bounds hold.
Percentages are natural densities among the eligible positive integers.

| Fraction with a crossing | Among all survivors of the fixed test | Within every surviving observed parity/residue class |
|---|---:|---:|
| 50% | 152 | 393 |
| 90% | 209 | 517 |
| 99% | 296 | 651 |
| 99.9% | 387 | 773 |
| 99.99% | 481 | 889 |

For example, the 99% ensemble deadline is 167 additional steps. The
density remaining at 129 is exactly
210897094560302907371 / 604462909807314587353088. The deadline for 99.9999%
of this ensemble is 675. These figures concern the fixed test at 129. The
earlier size-dependent growing sieve defines a different set at large n.

To reproduce the densities, keep three quantities at ordinary time t:
the number p of odd moves, y mod 9, and a flag for a forced halving immediately
after an odd move. For a free state the next shortcut parity has two equally
large classes of lifts. An even state of residue r uses the table row for
5r mod 9, then halves to residue 5r. An odd state has weight one, goes to
3r+1 and forces the next halving. Test the crossing at the current clock
before advancing. The denominator doubles each step. A forced step therefore
doubles its surviving numerator, and a free step contributes either one
copy of it or zero to each child.

These are exact counts of periodic sets. A word of h shortcut parities
specifies one class mod 2^h. Its two lifts mod 2^(h+1) produce h-step
states differing by the odd number 3^p, so the next bit splits evenly.
The Chinese remainder theorem makes the initial residue mod 9 independent.
In particular, no model of independent steps on the trajectory of a fixed
integer is assumed. The checker compares its first thirteen entire tails
with direct exhaustive enumeration of a complete common period. Prior
context for the unweighted stopping-time distribution is
[Lagarias's survey of Terras and Everett](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/node4.html).

For the last column, one observed class fixes the starting residue mod 9 and
the free shortcut parities needed to process the test through time 129.
Complete the final shortcut, placing its next free boundary at 130 or 131.
If a forced halving at 130 already crosses, that class has already succeeded.
All continuations of every other class have free parity bits from its boundary.
For the same boundary time and residue, the larger initial p gives a larger
multiplier for every continuation and hence the larger tail. Only eight
maximal triples survive this comparison. Take the maximum of their exact
tails, preserving all classes' individual guarantees. This gives the last
column. In each displayed case a worst class comes from 65 consecutive odd
shortcut moves and is at time 130 with residue 8. The earlier conditional
first-crossing theorem through 10,000 odd moves covers every displayed time,
so the crossings counted here give actual witnesses.

## A deadline when an orbit ceiling is known

Let B≥n>1 and let q be the least positive integer with n B^q>B(B−1)^q.
Put

    D(B,n) = q + floor(log2(3^(q−1))).

For every t≥D(B,n) there is a crossing at t or the closed prefix through t
contains a value greater than B. A certified upper bound B for the whole
orbit thus gives an explicit deadline for its first crossing. One can choose
q by integer comparisons alone. Equivalently it is one more than the floor
of log(B/n)/log(B/(B−1)).

Proof: an odd step z→3z+1≤B increases the correction factor by
1+1/(3z)≥B/(B−1). A halving preserves the correction. Thus, for a prefix
below the ceiling, B^p 3^p n≤(B−1)^p 2^e y. Absence of a crossing implies
2^e≤3^p, since a≤b, and consequently B^p n≤(B−1)^p B. Hence p≤q−1,
e≤floor(log2(3^(q−1))) and t<D. Lean checks this theorem. It
strengthens the earlier 1+floor(9B(B−n)/n) bound at large B/n.

## Arbitrarily late, exactly prescribed crossings

For any k≥3 there are infinite explicit progressions with first crossing
2k+J(k). For j=0,1,... let w_j cycle through

    4/9, 1/3, 2/3, 1/3, 2/3, 2/9.

Here J(k) is the smallest j with w_j·3^k<2^(k+j).
For instance, k=50, 100, 1000 give times 129, 257, 2585.
In this construction J(k)=k log2(3/2)+O(1).

Take n=2^k m−1 with 3 not dividing m, and choose 3^k m=1 mod 2^(J+1).
Both conditions are compatible by the Chinese remainder theorem. Choose
m≥9·2^J. After i≤k shortcut odd moves the state is 3^i 2^(k−i)m−1.
Before time 2k the states at completed pairs are odd and have multiplier
(3/2)^i≥1. At the first odd output the weight is 1/3. At each subsequent odd
output the weighted multiplier is at least (2/9)·3·(3/2)^i≥1.
The state after k pairs is 3^k m−1. It is −1 mod 9 and is followed by enough
halvings that the even-state weights through j=J follow the six-row cycle.
At this first crossing, if w_J=a/b, the genuine witness inequality reduces
to m(b·2^(k+J)−a·3^k)>b·2^J−a. The bracket is a positive integer and the
chosen lower bound on m suffices. The construction certifies the exact time
with no upper limit on k.

There are infinitely many **convergent** examples at each such clock as well.
Set m=(2^h+1)/3^k, taking h=3^(k−1)s with s arbitrarily large, odd and prime
to three. Then 3^k divides 2^h+1 exactly and the k pairs end at the power
of two 2^h. Indeed v₃(2^s+1)=1 when s=1 or 5 mod 6, and each cubing raises
v₃(x+1) by one since x²−x+1=3 mod 9 when x=−1 mod 3. Large h satisfies the
required size and halving conditions.

## How small could a bound depending only on n be?

Write δ=log2(3/2), c=2+δ=1+log2(3). For any k and n=2^k m−1 with
n≠2 mod 3, Lean proves that if 9·2^(k+j)≤2·3^k, there is no crossing
through ordinary time 2k+j. Even a sequence of j consecutive halvings
cannot offset the multiplier already accumulated. For n=2^k−1 this
already rules out any smaller leading coefficient than c in a uniform
logarithmic bound.

In fact every fixed additive allowance beyond c log2(n+1) also fails.
Take a≥13, b=2·3^(a−1)−2, u=(2^(b+2)−1)/3^a, n=2^(a+1)u−1.
The earlier ternary lifting identity gives u=1 mod 3. There are a odd
shortcut moves, a bridge consisting of one odd move and three halvings,
then b more odd shortcuts. The bridge starts at 8·2^b−3 and ends at 3·2^b−1.
The last climb ends at 3^(b+1)−1. The first climb is protected as above.
The starting multiplier is large enough to keep the bridge and the entire
second climb protected. After T=2(a+b)+4 ordinary steps the slope is
(3/2)^(a+b+1)/4. Through the next floor(δ(a+b+1)−log2(18)) ordinary steps
even all halvings leave the weighted multiplier at least one.
The integer barrier including the bridge and all intermediate states is
kernel-checked in two_rise_wait.

Consequently τ(n)>c(a+b)−O(1). Since log2(n+1)<b+3−δa and
log2(log2(n+1))≤a log2(3)+O(1), this gives starts with

    τ(n) ≥ c log2(n+1) + c log2(log2(n+1)) − O(1).

This is a lower bound. It also delays genuine witnesses found by the
two-odd-source table. Longer inverse paths can give other kinds of meetings.

A total computable deadline in n alone which always guarantees a crossing
would exclude all unbounded components by the [component criterion](CountCrossings.md).
Conversely if all components are bounded, searching for the first crossing
terminates on every start and defines a total computable clock. Neither the
finite interval nor the density calculation resolves that equivalence.
The Collatz target additionally requires exclusion of other positive cycles.

## Reproduction

In this directory with Lean 4.33.1, Python 3, and a C++17 compiler with GMP:

```sh
out=$(mktemp -d)
export LEAN_PATH="$out"
for mod in CollatzSwitchCore CollatzTwoOddSwitch CollatzExcursionBarrier CollatzCountCrossing CollatzCountCertificate CollatzFirst150 CollatzWaitingTime CollatzWaitingBarrier CollatzCeilingClock; do
  lean -j1 -o "$out/$mod.olean" "$mod.lean" || exit 1
done
python3 waiting_times.py --csv "$out/residuals.csv"
cmp "$out/residuals.csv" waiting_residuals.csv
g++ -O3 -std=c++17 waiting_box.cpp -o "$out/waiting_box" -lgmpxx -lgmp
"$out/waiting_box" 4294967296
```

Lean checks the general progression transfer and all three record replays,
the ceiling deadline and the one- and two-climb delay inequalities. The
finite upper bounds, density tables and their asymptotic interpretation
use the separate exact programs and mathematical arguments above.
