# OEIS A268084 — verified linear growth and exact cases

The [Left to Solve statement](https://lefttosolve.com/p/oeis-a268084/) asks for the two minima in a [comment on OEIS A268084](https://oeis.org/A268084). For a binary word $w$, let $D(w)$ count distinct nonempty abelian-square factors, and let $T(w)$ count their anagram classes. Such a factor consists of two consecutive blocks of equal length and equal weight, where weight means the number of ones. For example, 0101 and 0110 count twice for $D$ and once for $T$. Repeated occurrences of the same word add nothing to either count.

## Unrestricted result

[**A268084Linear.lean**](A268084Linear.lean) proves the following for every $n\ge4$.

$$
\left\lceil\frac{n}{2^{48}}\right\rceil
\le \min_{|w|=n} T(w)
\le \min_{|w|=n} D(w)
\le \left\lfloor\frac n4\right\rfloor.
$$

Both minima therefore grow linearly. **The exact conjecture remains open in this work.** It requires the leftmost lower bound to be $\lfloor n/4\rfloor$. The inequality $T(w)\le D(w)$ follows by taking the image under the anagram map. The upper bound is attained by the construction $0^{\lfloor(n-1)/2\rfloor}1\,0^{\lfloor n/2\rfloor}$, since an abelian square cannot use its single one. For lengths 1 through 3 both minima are zero.

This formalizes the main conclusion of the [previous written proof](A268084Linear.md). The Lean argument uses the first position at each prefix count, and radii chosen at individual centers. Its details differ from the subdivision in the written proof.

1. Project the prefix walk onto a majority letter. A type is determined by the count of this letter in a half and the half-length. Call the former the width. If many widths occur, the count follows immediately.
2. On a long interval where a width is absent, the second differences of the first positions in the columns have a restricted sign pattern. In the sparse case this gives a sign common to many widths on nested intervals. Triangular averaging yields ordered slopes.
3. Near each selected center, locate a radius with sufficiently many present widths. Control long secants by the averaged slopes. Repeated halving either yields a type in the desired slope interval or transfers that control to the next shorter width. At most 14 choices of scale can charge the same type.
4. Well-separated centers give disjoint slope intervals. A packing estimate bounds the sum of the radii from below, so the contributions give a linear lower bound. The losses in these estimates are too large for the sharp conjecture.

The main declarations are `Extremal.Projection.linear_word` and `Extremal.Projection.linear_minima`.

## Exact lower bounds in special cases

* [A268084OneMixed.lean](A268084OneMixed.lean) proves the conjectured lower bounds for any word with at most one anagram class of squares containing both letters. Such a word has at most six runs or is alternating of length seven. In particular, the remaining critical obstruction from [the earlier reduction](A268084Rigidity.lean) must have at least two mixed types.
* [A268084Pairs.lean](A268084Pairs.lean) gives another sharp lower bound. Call a word 2-balanced if any two factors of the same length differ in weight by at most two. Write $k=\lfloor n/4\rfloor$. Assume that in every pair $d,2k+1-d$ for $1\le d\le k$, at least one length has weights differing by at most one. Then a 2-balanced word contains at least one square half-length in each pair. In particular $T(w),D(w)\ge k$. This includes all 1-balanced words.
* [A268084Distinct.lean](A268084Distinct.lean) estimates the excess of distinct words over types. For example, in a factor $a^X u a^z v a^Y$ where $u,v$ are anagrams containing the other letter and $X,Y,z\ge r$, one gets at least $(r+1)\lfloor(r+1)/2\rfloor$ distinct square words and can add the excess over $r+1$ to $T(w)$. The theorem `layers` combines families at different letter counts.

The [periodic argument](A268084Periodic.md) explains why a missing half-length has a common threshold and gives a more general divisibility statement. The Lean file proves the threshold and the odd-sum case needed for the count. The [adjacent case](A268084Adjacent.md) treats $d,d+1$ even if both ranges are two. The general divisibility statement and the adjacent case are written proofs only.

## The remaining pair question

Can both $d$ and $2k+1-d$ be missing in a 2-balanced word of length $4k$ when both weight ranges are two? [A268084PairSearch.cpp](A268084PairSearch.cpp) looks for such a word. It fixes the first letter by complementation, rejects prefixes violating balance or containing a forbidden square, and uses sign alternation from the threshold theorem. If $d=1$ is missing the word alternates and $2k$ occurs. An exhaustive search found no such pair for multiples of four through length 84. This is computational evidence for the 2-balanced case only.

The unrestricted pair statement is false. The word 000100011100 has no square of half-length 2 or 5. It has four types, so it satisfies the requested bound of three.

## Reproduction

For Lean 4.33.1 with Mathlib v4.33.1, copy the named Lean files from this directory to the project root. In the same directory run the following commands.

```bash
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for name in A268084Rigidity A268084Seven A268084Parity A268084ParityMixed A268084Projection A268084Linear A268084OneMixed A268084Distinct A268084Pairs
do
  lake env lean -o "$name.olean" "$name.lean" || exit 1
done
lake env lean --stdin <<'LEAN'
import A268084Linear
import A268084OneMixed
import A268084Distinct
import A268084Pairs
#print axioms Extremal.Projection.columns_bound
#print axioms Extremal.Projection.linear_word
#print axioms Extremal.Projection.linear_minima
#print axioms Extremal.Single.run_shape
#print axioms Extremal.Single.single_lower
#print axioms Extremal.Single.critical_two
#print axioms Extremal.Single.criterion_two
#print axioms Extremal.Distinct.packing
#print axioms Extremal.Distinct.balanced
#print axioms Extremal.Distinct.layers
#print axioms Extremal.Threshold.threshold
#print axioms Extremal.Threshold.period_model
#print axioms Extremal.Threshold.cycle
#print axioms Extremal.Threshold.switch_obstruction
#print axioms Extremal.Threshold.incompatible
#print axioms Extremal.Threshold.pair_lower
LEAN
```

The four new modules passed the local axiom checks both with the research definitions and with the original declaration module `OMAStatements.S_oeis_a268084` in place of the local definitions. The 16 results listed above depend only on `propext`, `Classical.choice` and `Quot.sound`. No proof of the full statement is claimed.

To repeat the finite check, the optional numeric argument is the largest length. Runtime grows rapidly.

```bash
g++ -std=c++17 -O3 A268084PairSearch.cpp -o pairsearch
./pairsearch 84
```
