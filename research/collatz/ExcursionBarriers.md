# Descent or intersection with a smaller Collatz trajectory

Use the ordinary Collatz map C. Each odd operation and each halving counts as one step. A start n has a protected prefix through time J if every Cⁱ(n), 0≤i≤J, is at least n and cannot be reached by any 0<x<n at any time on the orbit of x. The source clock is independent and unbounded.

## A sufficient set with a growing test

Fix any nonnegative integer L. For n>1 let H be the least integer at least L such that n≤2^(3^(H+3)). Examine the target from time zero through time 2H+1 inclusive. Remove n if either of these events occurs.

- A value falls below n.
- An even value 2d is reached such that the least positive source for 2d using at most two odd operations is below n. [The five-formula residue table](GuardedSourceSwitches.md) evaluates this test using d modulo 9.

The survivors form a computable sufficient set. For **any** cutoff B, convergence on just the survivors above B is equivalent to convergence on all positive integers. Moreover, every prescribed positive target b prime to 3 has arbitrarily large ancestors with a protected prefix through this growing horizon. Take b=1 to get provably convergent examples. If a counterexample exists, its component also contains arbitrarily large such starts. The theorem leaves open whether every survivor converges.

### Why every component is represented

For fixed b and B, consider all values on trajectories from starts at most B which can subsequently reach b. This collection is bounded. An orbit that reaches b either has its last such value by its first visit to b, or b is periodic. In the periodic case the initial segment and the cycle are both finite. This argument also applies if other orbits diverge.

Take H large compared with that bound and with b. Choose a high dyadic multiple y=2ʲb with y+1 divisible by 3^(H+2). The proof lifts a residue by multiplying by 4^(3ʳ), which has the form 1+3^(r+1)v with v≡1 modulo 3. Starting above an exponent D, at precision 3^(r+1) an exponent j in [D,D+2·3ʳ) suffices. Write y+1=3^(H+2)m. The explicitly known source s=2^(H+2)m−1 reaches y after 2(H+2) ordinary steps.

Let n be the **least positive source that ever reaches y**, so n≤s. Every smaller source misses the entire trajectory of n up to its visit to y. Otherwise it, too, would reach y. The same argument excludes a drop below n before that visit. For positive z one has 2(C²(z)+2)≤3(z+2). Since y≡2 modulo 3, a final unpaired move into y must be a halving. These bounds show that reaching y from n takes more than 2H+1 steps. Our choice of y forces n>B, and the bound on j gives n≤2^(3^(H+3)). The exponent H for this construction may be chosen at least as large as any prescribed floor. Thus n also passes the test at its own least eligible H. After reaching y it takes j halvings to reach b.

Every positive integer has a descendant prime to 3: halve until an odd value and apply the odd operation. A converging survivor reaching this descendant transfers convergence to the original start. This proves sufficiency even after discarding all starts up to B. The executable sieve checks only the bounded forward prefix and its even targets. It never has to compute the abstract least source used in the proof.

### How thin the sufficient set is

The survivors have natural density zero. More explicitly, their count through X is O(X/(ln X)^c), where

    c = ln(84375/65536)/(8 ln 3) > 0.

Here is an elementary count, separate from the Lean formalization. Write T for the shortcut map that also performs one halving after an odd operation. For n between √X and X, choose k as the largest multiple of 8 at most log₃(log₂ X)−4. For large X the n-dependent H is at least k, so a survivor cannot have Tᵏ(n)<n. For p odd moves the shortcut value is (3ᵖ n + A)/2ᵏ with 0≤A≤3ᵏ−2ᵏ, by induction. If p≤5k/8 the multiplicative factor is at most (243/256)^(k/8). The additive term is at most 3ᵏ≤log₂ X, whereas n≥√X. For large X this forces a drop.

The k parity bits of the shortcut map occur exactly once among the 2ᵏ residues. Inductively, adding 2^(k−1) flips the last parity while preserving the previous k−1. For the fraction with p>5k/8, weight each word by (5/3)ᵖ. Its mean is (4/3)ᵏ, hence the fraction is at most (65536/84375)^(k/8). Counting complete residue periods and one partial period gives at most (X+2ᵏ) times this fraction, plus the first √X integers. Substitution gives the stated bound. This estimate uses only the forward-descent test. It is an upper bound on the number of survivors, with no inference about the convergence of an individual survivor.

## A stronger obstruction to a universal deadline

For every h≥0 there exist n>1 and k with 2ʰ(n+2)≤2ᵏ such that the full prefix through time 2k+1 is protected. Consequently no fixed additive constant A makes 2 log₂(n+2)+A a universal deadline for a descent or a meeting, even if the source clock is unbounded. Convergence of these particular logarithmic witnesses is left open. The independent result above proves convergence of arbitrarily long protected prefixes when the target b is 1.

For the construction take a=2h+6, k=2·3^(a−1)−1 and let 2^(k+1)=1+3ᵃu. The binary power identity follows by cubing from 4=1+3. From s=2ᵃ·2u−1 the first a shortcut odd moves reach z=4(2ᵏ−1)+1. Four ordinary moves from z reach 3·2^(k−1)−1. A further k−1 odd shortcuts reach y=3ᵏ−1. The inequality 8·2ʰ·2ᵃ≤3ᵃ gives 2ʰ(s+2)≤2ᵏ. Choose the least ancestor of y again and apply the two-step growth bound. Starting anywhere at or below s, time 2k+1 is too short to reach y.

## Numerical replay and formal verification

For n=27 the first smaller-source meeting occurs at time 95, at 46=C(15). The first strict descent comes a step later, to 23, and 1 is reached at time 111. To exclude even arbitrarily late source times before target time 95, the Lean certificate rules out all visits to C⁹⁴(27)=92 by smaller starts using strong induction and short descent certificates.

For the computable sieve, the 999,999 integers from 2 through 1,000,000 leave 314 survivors with L=64 (ordinary times 0 through 129). All 314 reach 1 by direct iteration. This finite count is a separate calculation.

Compile the three short dependency stages in the repository's research/collatz directory with Lean 4.33.1 and its bundled Std library:

```sh
export LEAN_PATH="$PWD"
lean -o CollatzSwitchCore.olean CollatzSwitchCore.lean
lean -o CollatzTwoOddSwitch.olean CollatzTwoOddSwitch.lean
lean -o CollatzExcursionBarrier.olean CollatzExcursionBarrier.lean
python3 growing_sieve.py 1000000 --floor 64
```

The formal statements include `sufficient_fast_test`, `growing_target_barriers`, `logarithmic_barrier` and `first_witness_27` in the namespace `CollatzGuardedSwitch.Excursion`. Only the standard axioms used by the project appear.

The literature uses “sufficient set” for a set whose members' trajectories collectively intersect every trajectory. Arithmetic progressions are a known example. The set used here is defined by a trajectory test and the size of the original integer. [Monks et al., *Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph*](https://arxiv.org/abs/1204.3904). The project still requires a proof that every positive start reaches 1. [Exact project target](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture).
