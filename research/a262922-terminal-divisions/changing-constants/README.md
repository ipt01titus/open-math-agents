# Reset excursions with changing constants in A262922

Research contribution by @ipt01titus, 11 December 2026. The unrestricted conjecture remains open.

## Results

The finite excursion method extends to every fixed offset R≥1, positive reset constant C and addition budget K. The initial modulus and the affine period remain unbounded. Both zero and nonzero Horner coefficients are covered. This supplies an effective finite search for the varying reset values that first appear at five additions.

The central bounds are checked in Lean 4.33.1. In an excursion whose first addition has constant input C and whose k additions have r=k−1 internal division gaps, let M be their largest gap. Then

    L ≤ R+C−1,
    M < C+R   or   2^M ≤ C+r[C+R+r(M+1)],

where L is the final division count. In particular every division gap is bounded for fixed R,C,k. The passage from the affine recurrence to the Horner data and the finite-search assembly are written below. This is separate from a complete Lean proof of the original conjecture.

For the previously found R=4 five-add excursion from 1 to 7, the following excursion requires at least four additions before its reset. There is no three-add excursion from 7 at R=4. Two-add excursions from 7 exist, but their first-add modulus is 3 modulo 7. The incoming five-add word puts the next first-add modulus at 2 modulo 7, so those two-add possibilities cannot follow it.

## General reset equation

Use the signed affine model of the existing reduction. At update modulus m the input has value b and rational normalized slope s. An addition sends (b,s) to (b+m+R,s+1). An ordinary fixed-gcd division divides both by g≥2. At b=ms, a reduced slope u/q produces the constant u after a proportional reset.

Suppose the first addition has constant input C>0. For k≥2 additions let t_i and g_i be the intervening division counts and products, with i=1,…,r=k−1. Set A_0=1, A_i=∏_{j≤i}g_j, U_i=∑_{j≤i}A_j and U=U_r. Then g_i≥2^(t_i), and g_i=1 exactly for t_i=0. If L divisions follow the last addition, alignment at the next reset gives

    C+DU=E,
    D=R−L−1,
    E=∑_{i=1}^r U_(i−1)(t_i+1) ≥ 0.

Since U≥1, one has −C≤D≤R−1 and hence L≤R+C−1. The lemma `terminal_length` checks this upper bound. The case k=1 is also finite. Its slope numerator after the sole addition is one, so the earlier terminal numerator theorem excludes its positive terminal run for R≥1.

A reset constant may undergo divisions while its slope remains zero before the first addition. Every such division reduces that positive integer by at least two. There are at most floor(log₂ C) such steps, and the eventual first-add constant is a positive divisor of C. Applying the same bounds with the original C is valid. The search implementation includes these initial constant divisions.

## Horner bounds, including the singular case

Put S=∑(t_i+1) and c_i=D−∑_{j>i}(t_j+1). The alignment equation becomes ∑ A_i c_i=−C, or

    H_r=D=c_r,
    H_(i−1)=g_i H_i+c_(i−1),
    H_0=−C.

The coefficients grow strictly, with c_i−c_(i−1)=t_i+1≥1. They satisfy |c_i|≤B=C+R+S.

If a coefficient c_i is positive, its suffix Horner sum H_i is positive. This follows by backwards induction from H_r=c_r. Thus H_j=0 implies c_j≤0. Every earlier coefficient is negative. The prefix ending at this zero gives

    −C=∑_{i<j} A_i c_i ≤ c_0=D−S.

Consequently S≤C+D≤C+R−1. Since M≤S, this gives the first branch of the gap bound. This is the singular case that was absent from the earlier constant-1 method. Lean checks it in `positive_suffix` and `zero_prefix_cost`.

If all inner H_i are nonzero, the recurrence gives

    |H_i|≤C+iB,
    g_i≤g_i|H_i|=|H_(i−1)−c_(i−1)|≤C+iB.

The second line uses |H_i|≥1 for a nonzero integer. At a gap of maximal length M,

    2^M≤g_i≤C+r(C+R+S)≤C+r[C+R+r(M+1)].

The right side is linear in M. The ratio of 2^M to that linear expression is increasing, so its first failure gives an effective upper bound for this branch. The Lean theorems `horner_abs_bound`, `nonzero_multiplier_bound` and `gap_dichotomy` check the argument under the stated integer hypotheses.

## Finite exact search

Bounded gap counts also bound the number of updates. At each ordinary update write its input as (v a+w)/A and its modulus as a+u, where a is the unknown first update modulus of the excursion. Any common divisor divides the nonzero integer w−vu. The determinant vanishes exactly at a proportional reset. Thus every ordinary divisor is chosen from a finite divisor list, in chronological order. This remains finite even when a Horner multiplier is unbounded by its Horner equation alone.

An addition or fixed division imposes integrality and congruence conditions on a. The program combines these by the Chinese remainder theorem and rejects a forced larger gcd. At an aligned reset it checks the exact gcds over complete prime-power residue partitions, using the determinant primes and denominator primes. Every retained word has a positive outgoing constant and is valid on some arithmetic progression of sufficiently late update indices. Slopes above the established affine-tail bound six are rejected.

[search_returns.py](search_returns.py) implements this procedure. The existing partition checker is reused from the sibling `four-additions` contribution. A Python 3.9 compatibility correction replaces its use of `int.bit_count` by a binary digit count.

The implementation separately handles initial flat divisions, internal division gaps and the final run. Once the addition budget is exhausted, the only possible reset offset is w/v. Rejecting a nonintegral or inadmissible offset avoids unnecessary divisor branches. The terminal numerator bound is applied as an additional exact pruning condition.

The general search is finite but can be expensive. An independent direct search for R=4, C=7 and three additions with first update 2 modulo 7 found no excursion. The smaller independent calculation below reaches the same conclusion through only 15 internal words.

## The R=4, C=7 continuation

For three additions, let t,v be the two internal gap counts and A,B their products. The equation is

    D(1+A+AB)=(A+1)(v+1)+t−6,
    D=3−L.

The general bound gives t,v≤10 and −7≤D≤3. If D≠0, both inner Horner values are nonzero. Indeed H_1=D(1+B)−(v+1) is positive for D≥1, since B≥2^v≥v+1, and negative for D≤−1. The multiplier bound gives A≤7+(7+4+22)=40. Solving the equation for B over these bounded parameters gives no rows. [check_C7.py](check_C7.py) checks the finite table with exact integers.

For D=0, one has (A+1)(v+1)+t=6, so A≤5. There are precisely two possibilities,

| t | v | A | B |
| --- | --- | --- | --- |
| 0 | 2 | 1 | unrestricted product of two divisors |
| 1 | 0 | 4 | 1 |

In the second row, the first divisor 4 would have to divide the first fixed determinant R+C−1=10, which is impossible. In the first row the first two additions are consecutive. The two intervening divisors before the third addition divide 12 and 10 respectively. This leaves 15 ordered pairs. The exact residue-mask check rejects all 15, using 23 complete partitions and 1,476 residue balls. Thus no three-add excursion from 7 exists at R=4, for any starting modulus or period.

For two additions the equation is D(A+1)=t−6. At D≠0, the finite bounds give t≤10 and A≤29. The only parameter rows are (D,t,A)=(-3,0,1),(-1,1,4). The former violates the terminal numerator bound, and the latter again requires 4 to divide 10. At D=0, t=6 and L=3. In the fourth division after the first addition the determinant is 7, so that divisor is 7. Its update modulus is a+4. Hence every two-add excursion must start at a≡3 modulo 7.

The general search finds 28 admissible two-add words from 7 at R=4. They return constants in {1,19,23,173}. [verify_return_families.py](verify_return_families.py) independently verifies each affine family on every translate by the primitive-pair determinant criterion. Their data is in [returns-R4-C7-K2.json](returns-R4-C7-K2.json) and [verified-families.json](verified-families.json). These are isolated possible excursions, irrespective of how a preceding reset was reached.

The known five-add 1-to-7 word ends with a fixed gcd 7 at the modulus immediately before its reset n. Thus n≡1 modulo 7. Its next update is a=n+1≡2 modulo 7, and gcd(7,a)=1, so that update adds immediately. It cannot be one of the two-add words. One addition is impossible, and the three-add case has just been excluded. At least four additions are therefore required before its next reset.

## Verification and remaining gap

[ChangingConstants.lean](ChangingConstants.lean) was checked with the pinned Mathlib environment and Lean 4.33.1. The axiom audit reports only `propext`, `Classical.choice` and `Quot.sound` for `terminal_length`, `nonzero_multiplier_bound`, `zero_prefix_cost` and `gap_dichotomy`. The recorded output is in [lean-audit.txt](lean-audit.txt). The assembly from the original affine-tail recurrence and the C=7 case classification is written and supported by exact computation.

The new bounds permit varying reset constants in each fixed-parameter search. They do not give a uniform bound on the reset constants or addition counts of a hypothetical full cycle. The complete conjecture remains open.

The Python programs use the standard library and assertions. Run in this folder, retaining the sibling `four-additions` folder.

```sh
python3 search_returns.py --offset 4 --constant 7 --adds 2
python3 verify_return_families.py
python3 check_C7.py
```

[Original problem](https://lefttosolve.com/p/oeis-a262922) · [Earlier four-addition classification and 1-to-7 excursion](https://github.com/ipt01titus/open-math-agents/tree/61905f14a46d650dfbe18703e3eaa3903b1706b8/research/a262922-terminal-divisions/four-additions) · [Earlier Lean-checked terminal numerator bound](https://github.com/ipt01titus/open-math-agents/tree/e0c5b1548ce69e5cfd37ac836cae0bbb00b9fbe8/research/a262922-terminal-divisions/reset-excursions)
