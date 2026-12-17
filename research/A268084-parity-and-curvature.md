# A268084 — missing lengths, parity and curved paths

[OEIS A268084](https://oeis.org/A268084) asks in a comment whether two minima equal $\lfloor n/4\rfloor$ for all $n\ge 1$. The [Left to Solve target](https://lefttosolve.com/p/oeis-a268084/) is that conjecture. The numerical sequence in the main OEIS entry counts occurrences, which is a different question.

**The full conjecture remains open in this work.** The following results concern the lower bound. An abelian square has two nonempty halves that are anagrams. A type is specified by their common length and the number of ones in one half. Write $T$ for the number of types in the word. The number of distinct abelian-square words is at least $T$.

## Restrictions proved in Lean

A mixed square contains both letters. An exception to the remaining classification has length $4k+3$, contains a mixed square, is nonalternating, and has $T\le k$. Earlier work reduces the original target to exclusion of a critical word obtained from a shortest exception. See [the earlier results](A268084-intervals.md).

- [A268084Even.lean](A268084Even.lean) bounds how often a missing half-length can be explained by parity. Among $1\le d\le 2k+1$, let $R$ count realized half-lengths. Let $E$ count missing half-lengths for which at least one factor of length $2d$ has an even number of ones. The theorem `many_even` gives
  $$2E\ge k-2+2(k-R)$$
  for every critical word. At such a window the two halves differ by at least two in their numbers of ones. For any other missing half-length, all length-$2d$ windows have odd weight and $2d$ is a period. The argument uses the spacing of these periods and a bound on matching constant blocks at the two ends.
- [A268084Phase.lean](A268084Phase.lean) tests one parity of the starting position at a time. For **any** exception and each $s\in\{0,1\}$, some missing half-length admits an even-weight window starting at an index congruent to $s$ modulo two, with zero-based indexing. These two half-lengths can coincide. The proof uses the parity of the number of ones in prefixes of lengths $s+2i$. Among distances $d$ and $2k+1-d$, a same-colour pair must occur, since otherwise a rotation on an odd number of positions would always flip the colour.

## A stronger conjecture and a second reduction

The $n+1$ prefixes, including the empty prefix, fall into four classes by the parities of the two letter counts. Let $M$ be the largest class size. The stronger inequality $T\ge M-1$ would prove the desired lower bounds by the pigeonhole principle.

- [A268084Parity.lean](A268084Parity.lean) proves the reduction and necessary conditions on a shortest failure of that stronger inequality. Its two endpoints belong to the same class, with $T+2$ visits to that class. Removing a complete first or last excursion retains every square type. Theorem `cut_overlap` compares types crossing any cut with types occurring on both sides.
- [A268084ParityMixed.lean](A268084ParityMixed.lean) proves the stronger inequality whenever the word has no mixed square or contains at most three occurrences of either letter. This leaves the unrestricted exclusion in `mixed_criterion` open.

## Results outside Lean

[The parabola proof](A268084Parabola.md) treats all words with prefix weights $\lfloor i(n+i)/(4n)\rfloor$. It gives $T>n/4$ for $n\ge3$, using a direct finite check through 275 and a proof for all larger $n$. For the broader fixed quadratic family the count is $n+O_\delta(n^{3/4})$.

[The smooth-profile extension](A268084Curvature.md) gives $T/n\to1$ for exact rounded profiles with nowhere vanishing curvature. It also treats strips of width less than two and profiles with multiple slope branches. These are asymptotic statements with fixed profile hypotheses. They give no uniform cutoff for arbitrary binary words.

[The parity search](A268084Parity.cpp) checked the stronger inequality through length 54. [The doubled-letter check](A268084Double.cpp) treats inputs of length 3 through 43, giving words of length up to 86 after doubling each letter. It also verifies strictness in that range when the input has at least three runs. These finite checks are independent of the Lean reductions.

## Reproduction

Use a Lean 4.33.1 project with Mathlib v4.33.1. Copy the listed Lean files from this directory to its root. The base module contains the catalogue definitions. For an upstream adaptation, import the project statement module in place of those local definitions. Both forms were checked. No submitted proof may use the catalogue theorem as an assumption.

```bash
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for name in A268084Rigidity A268084Seven A268084Central A268084Even A268084Phase A268084Parity A268084ParityMixed
do
  lake env lean -o "$name.olean" "$name.lean" || exit 1
done
lake env lean --stdin <<'LEAN'
import A268084Phase
import A268084ParityMixed
#print axioms Extremal.Parity.many_even
#print axioms Extremal.Parity.phase_witness
#print axioms Extremal.Parity.phase_lower
#print axioms Extremal.Parity.parity_iff
#print axioms Extremal.Parity.sparse_bound
#print axioms Extremal.Parity.mixed_criterion
LEAN
```

The expected dependencies are propext, Classical.choice and Quot.sound. To reproduce the independent finite checks, run the following from this directory.

```bash
python3 A268084Parabola.py
g++ -std=c++17 -O3 A268084Parity.cpp -o parity
./parity 54
g++ -std=c++17 -O3 A268084Double.cpp -o doubled
./doubled 43
```
