# Reset excursions with at most three additions in A262922

Research contribution by @ipt01titus, 10 December 2026. The unrestricted conjecture remains open.

An affine tail has a positive integer stride T and, at an update modulus m, a normalized slope s. Increasing the index by T increases the input by Ts. An ordinary addition sends (b,s) to (b+m+R,s+1). An ordinary division with a fixed gcd g ≥ 2 divides both coordinates by g. At a proportional reset b=ms, writing s=u/q in lowest terms with u>0, the output becomes the constant u. These are the established signed affine edges of the project's reduction.

An excursion runs from a positive constant after a reset to the next reset. Count only additions and ordinary divisions before that next reset. Constant phases may divide before their first addition. The result below concerns excursions whose post-reset constant is 1, so that the first following update is an addition.

## Result

For R ≥ 4, an excursion starting at the constant 1 needs at least three additions. If it has exactly three, all the following conditions hold.

- R belongs to {4,6,8}.
- There is exactly one ordinary division between the first and second additions, and one between the second and third. Both gcds are 2.
- There are exactly R−2 ordinary divisions after the third addition.
- The next reset again outputs 1. Its modulus n satisfies n ≡ 1 (mod 7).
- The next first-add modulus is R+4 later than the previous first-add modulus.

Consequently two successive excursions starting at 1 cannot both have at most three additions. After any reset to 1, at least one of the next two excursions has at least four additions. This excludes every putative affine cycle containing a reset to 1 in which all excursions use at most three additions.

The finite arithmetic statements, including the exhaustive three-pattern classification, are checked by Lean. The transport of these statements through the affine-tail model is written below. This contribution does not close the open mixed branch for unrestricted addition counts or arbitrary reset constants.

## Numerator bound for a terminal division run

If L consecutive ordinary divisions end immediately before a reset modulus n, the numerator U of the reduced slope at the beginning of that run satisfies U>L.

Read backwards from the reset. Let P_j/Q_j be the reduced slope at distance j. Every Q_j divides the final reset denominator, which divides n. On multiplying a slope backwards by a gcd g, its numerator becomes a positive integer multiple of the previous numerator. If that numerator stays unchanged, then g divides the previous denominator. Since the ordinary gcd divides n−j, it then divides j too. It is coprime to the unchanged numerator. If the previous numerator equals j, remaining unchanged is therefore impossible. Starting with a positive numerator at distance zero, induction gives P_j>j at every distance j. This proves the bound.

The same arithmetic bound applies to positive integer inputs undergoing consecutive gcd divisions at n−L,…,n−1, by taking each slope to be the input divided by n. The Lean theorem `integer_division_run` verifies this application to positive integer divisions. The Lean statements `terminal_numerator` and `terminal_rat_numerator` check the reduced fraction argument.

## One or two additions

Suppose the first addition has input C>0 and modulus a. With only one addition and L subsequent divisions, proportionality at the next reset gives C+R=L+1. The slope immediately after the addition is 1, so the numerator bound gives L=0. This contradicts R≥1. An excursion in the range of the conjecture therefore has at least two additions.

For exactly two additions, put t for the number of divisions between the additions, A for their product and L for the final divisions. The slope just after the second addition is (A+1)/A in lowest terms. Thus L≤A. Also A≥2^t>t, and A=1 if t=0. Proportionality at the next reset gives

    C+(A+1)(R−1) = (A+1)L+t+1.

If L≤R−2, this equation implies C≤t−A≤0, impossible. Hence L≥R−1 and C≥t+1. If t=0, then A=1 and L≤1, contradicting R≥3. Thus t≥1 and C≥2. In particular the constant 1 cannot start a two-add excursion when R≥3. Lean checks the balance and its consequences in `two_add_geometry`, `two_add_balance`, and `no_two_add_from_one`.

## Three additions from 1

Let t,v count the divisions after the first and second additions, with products A,B. Let L count those after the third. The slope after that third addition is

    U/(AB),    U=1+A+AB.

Cancellation can occur in this fraction. The exact intercept equation is

    D U = (A+1)(v+1)+t,    D=R−L−1>0.

The identity and positivity of D are checked in `three_add_geometry`. Since A≥2^t>t and B≥2^v>v, this equation has exactly the following possibilities.

| t | v | A | B | D |
| --- | --- | --- | --- | --- |
| 0 | 1 | 1 | 2 | 1 |
| 0 | 2 | 1 | 4 | 1 |
| 1 | 1 | 2 | 2 | 1 |

For completeness, D≥1 gives U≤(A+1)(v+1)+t. If v≥3, then B≥2^v≥2v+2, contradicting t<A. The case v=0 also contradicts t<A and B≥1. For v=1 the inequalities force B=2, D=1, and A=t+1. Then 2^t≤t+1 permits only t=0,1. For v=2 they force A=1,t=0,B=4,D=1. The theorem `three_add_classification` proves this exhaustive classification with standard axioms.

In the first row the reduced slope after the third addition is 2. Hence L<2, while D=1 gives L=R−2≥2. In the second row there would be two consecutive gcds equal to 2, at consecutive update moduli. Both moduli would be even, which is impossible.

In the remaining row the slope after the third addition is 7/4. The numerator bound gives L<7. Together with L=R−2 this gives R≤8. The first fixed division is by 2, from input a+R+1 at modulus a+1, so R is even. This leaves R=4,6,8.

Along the final division run, each reduced numerator divides the one before it. In particular every numerator divides 7. At the final ordinary division, the gcd divides n−1 and is coprime to every denominator, since these divide n. This gcd must divide the preceding numerator and be greater than one. It is therefore 7, and the next numerator is 1. Thus the reset modulus is 1 modulo 7 and the reset outputs 1.

The first-add modulus is a. Since t=v=1 and L=R−2, the reset modulus is n=a+R+3. The next first-add modulus is n+1=a+R+4. If the following excursion also had at most three additions, the same classification would give the next reset modulus n+R+4, also 1 modulo 7. This would require 7 to divide R+4, which fails for R=4,6,8. The last modular contradiction is checked in `no_adjacent_three_add`.

## Verification

[ResetExcursions.lean](ResetExcursions.lean) contains the numerator bound and excursion identities. [Classification.lean](Classification.lean) contains the finite classification and final modular contradiction. They use Mathlib and can be checked with Lean 4.33.1 in the project's pinned environment. The axiom audit reports only standard axioms for the checked declarations.

[verify_excursions.py](verify_excursions.py) tests 65,000 choices of R=4,…,16 and first-add modulus a=1,…,5000 with exact fractions, and checks 19,937 terminal division runs. Its positive control at R=2 has two additions and returns to 1, as expected. Tests support the written assembly and do not exhaust unbounded R or starting moduli.

All three exceptional offsets admit isolated three-add excursions. The examples below are verified on positive lifts of a common stride. Each next excursion requires a fourth addition before its next reset.

| R | First addition at a | Reset at n | Certified stride |
| --- | --- | --- | --- |
| 4 | 57 | 64 | 47040 |
| 6 | 279 | 288 | 1552320 |
| 8 | 14389 | 14400 | 71971200 |

The stride is chosen so that the fixed gcds are constant on every lift by the determinant criterion. The script replays lifts 1,2,7,103 as exact integer calculations, including the final growing gcd. These examples also require the global return condition in a proof of the complete conjecture.

[Original problem](https://lefttosolve.com/p/oeis-a262922) · [Existing signed affine reduction](https://github.com/ipt01titus/open-math-agents/blob/62906f79b1c15b0c6d5126eac5aa8f5d59244b36/reductions/oeis-a262922.R2.H2.R1.lean) · [Earlier terminal-block bound](https://github.com/ipt01titus/open-math-agents/tree/b05f2fa46c9dd8c7238e0505d348e12487a42298/research/a262922-terminal-divisions/sieve)
