# Exact stride compatibility for A262922 affine reset words

Research contribution by @ipt01titus, 12 December 2026.

**The original conjecture remains open.** This package supplies a kernel-checked
arithmetic criterion for an individual affine lane and exact least-stride
certificates for 29 previously published local reset words. It proves neither
the exact root target nor the absence of arbitrary closed affine cycles.

## Exact fixed-gcd criterion

Let the input at an update modulus m be B, with reduced normalized slope p/q,
where q>0 and gcd(p,q)=1. Put g=gcd(B,m)>0 and h=qB-pm. Assume h is nonzero,
as for an ordinary fixed-gcd lane. A stride T>0 gives the value increment
S=Tp/q, which must be integral. Then

\[
 \gcd(B+kS,m+kT)=g\quad\hbox{for all sufficiently large integers }k
 \quad\Longleftrightarrow\quad
 qg\,\operatorname{rad}(|h|/g)\mid T.
\]

Here rad is the product of the distinct prime divisors, with rad(1)=1. The base
gcd condition is essential. The criterion governs the same ordinary operation
on a single residue lane. It also covers additions by taking g=1.

This criterion is the arithmetic already underlying the earlier all-translates
verifier. The contribution here is its explicit exact-stride formulation, its
Lean formalization for eventual tails, and the least-stride certificates. No
claim of priority is made for the primitive-pair determinant observation.

### Proof

Write B=ga and m=gb. The pair (a,b) is primitive. Constancy of the gcd at two
successive translates forces g to divide both T and S. Since qS=pT and (p,q)
is primitive, there is an integer v such that T=gqv and S=gpv. Thus it remains
to characterize

\[
 \gcd(a+kvp,b+kvq)=1.
\]

Put D=qa-pb=h/g. If a prime l divides both translated coordinates, it divides
D. If every prime divisor of D divides v, the same l would divide the initial
primitive pair, a contradiction. This proves sufficiency.

Conversely suppose l divides D but does not divide v. Choose Bezout
coefficients alpha*p+beta*q=1 and set W=alpha*a+beta*b. Modulo l,

\[
 a\equiv pW,\qquad b\equiv qW.
\]

As v is invertible modulo l, choose k with W+kv=0 modulo l. Both translated
coordinates are then divisible by l. This bad residue recurs at arbitrarily
large positive k, contradicting eventual constancy. Hence every prime divisor
of D divides v. For nonzero D this is exactly rad(|D|) dividing v, which gives
the displayed criterion.

## Formal scope

[PrimitiveClock.lean](PrimitiveClock.lean) imports only Mathlib. Its main theorem
`A262922.PrimitiveClock.lane_tail_clock` states an exact equivalence with the
existence of v and the prime-divisor condition above. It assumes the base pair
has been divided by g and is primitive, the direction (p,q) is primitive, and
qS=pT. It does **not** assume in advance that g divides either increment.

The file also proves the following reusable steps.

- `primitive_clock` gives the prime criterion for every integer translate.
- `tail_iff_all` converts any nonnegative tail to all integer translates.
- `primitive_tail_clock` gives the prime criterion for any eventual tail.
- `scaled_tail_clock` handles a prescribed positive fixed gcd.
- `increments_divisible` derives g dividing S and T from the tail itself.
- `stride_factor` derives T=gqv and S=gpv from those divisibilities.

The equivalence is formalized with prime divisibility. The radical shorthand
and its least-positive-divisor interpretation are explained in the written
proof. The original affine-tail reduction is not copied into this package.

Lean 4.33.1 with the project's pinned Mathlib accepted every declaration. The
axiom audit [lean-audit.txt](lean-audit.txt) lists only `propext`,
`Classical.choice`, and `Quot.sound`. The source contains no sorry, added axiom,
or native_decide.

## Combining a local word

For a finite local word with its input values and reduced slopes fixed at a
base modulus, compute the displayed clock for each ordinary lane. At its
proportional reset also include the reduced slope denominator q. The least
stride preserving the local word on every sufficiently late translate is the
lcm of these integers. This requires the base ordinary gcds and reset alignment
to hold, and eventual positivity of the local inputs.

The reset is treated separately. With input p*m/q and q dividing m and T, the
reset gcd on a translate is (m+kT)/q. It exceeds one for sufficiently large k,
and the output is p. Its gcd need not be constant.

For the known R=4, C=1 word with first-add modulus 53, the ordinary gcd list is

    1, 2, 1, 8, 1, 2, 1, 3, 1, 2, 7.

The reset is at modulus 64 and has reduced input slope 7/64. Its ordinary lane
clocks, in order, are

    1, 4, 6, 16, 80, 160, 992, 576, 608, 448, 3136.

Their lcm, already divisible by the reset denominator, is

\[
 T_{\min}=83\,119\,680=2^6\cdot3^2\cdot5\cdot7^2\cdot19\cdot31.
\]

The previously recorded stride 52,365,398,400 is 630 times larger. The word
is valid at first-add moduli 53+k*T_min for every k>=1 and returns to constant
7. At k=0 the formal reset has gcd one, so that translate is deliberately
excluded. There is no claim of a genuine recurrence reset at modulus 64.

## Exact computation

[check_clocks.py](check_clocks.py) certifies this word and the 28 two-add returns
from C=7 in the earlier contribution. It computes the lcm clocks and checks
them independently using the earlier primitive-pair determinant criterion,
without factoring the determinant in that second check. For every prime factor
of a proposed least stride it verifies that removing that prime fails at least
one lane condition or the reset denominator condition. All accepted strides
must be divisible by the lcm, so these checks also audit each required prime
power. Four widely separated translates of each word are replayed directly
through the recurrence, including the actual proportional reset.

The results are in [clock-certificates.json](clock-certificates.json). All 29
words passed. There are 198 prime-removal checks and 116 direct local recurrence
replays. These are exact Python computations with assertions enabled, separate
from the Lean proof of the general arithmetic criterion.

Run from this directory, keeping the sibling `changing-constants` contribution.

```sh
python3 check_clocks.py
```

To check the Lean file, run the following in a Mathlib environment matching the
project.

```sh
lake env lean /path/to/PrimitiveClock.lean
```

## The unresolved global step

For a proposed *complete* affine period, its length T must satisfy all lane
clocks simultaneously. Starting phases, successive reset constants, and the
return of the full affine data must also agree. A large common stride for one
short local word leaves all intervening updates unspecified. It is not a
complete period and cannot be substituted for one.

The exact clocks give a necessary and sufficient test for the stride of each
already specified local word. They do not bound the number or the constants
of reset excursions in a full hypothetical cycle. This is the remaining gap.

## Sources

- [Exact problem and current reduction status](https://lefttosolve.com/p/oeis-a262922/agent.txt)
- [Earlier 1-to-7 word](https://github.com/ipt01titus/open-math-agents/tree/61905f14a46d650dfbe18703e3eaa3903b1706b8/research/a262922-terminal-divisions/four-additions)
- [Earlier 28 C=7 families and all-translates verifier](https://github.com/ipt01titus/open-math-agents/tree/faae05a3bcb097093992968403f32322f6ea7d2f/research/a262922-terminal-divisions/changing-constants)
