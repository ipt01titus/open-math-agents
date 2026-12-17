# A268084 — a linear lower bound and Lean results

The [project statement](https://lefttosolve.com/p/oeis-a268084/) asks about the two minima in an [OEIS comment](https://oeis.org/A268084). Write $D(w)$ for the number of distinct nonempty abelian-square factors of a binary word and $T(w)$ for their number up to anagram. These count words and classes, respectively. Counting occurrences with multiplicity is a different problem.

## A written proof for all words

[A268084Linear.md](A268084Linear.md) gives the bounds

$$
2^{-48}n\le \min_{|w|=n} T(w)\le \min_{|w|=n} D(w)\le\lfloor n/4\rfloor
\qquad(n\ge4).
$$

This gives the order of growth of both minima. The upper bound uses one copy of a letter at the centre. For the lower bound, the proof projects prefix counts onto the majority letter. Missing widths impose midpoint inequalities. Triangular averaging gives strictly ordered slopes on suitable subintervals. A pairing argument accommodates exceptional widths. Halving long secants then assigns square types to disjoint slope intervals. The proof is informal and has no claim of priority. The conjectured sharp constant remains open here.

## What Lean verifies

These results build on [the previous parity work](A268084-parity-and-curvature.md). None uses the written linear bound as an assumption.

* [A268084Projection.lean](A268084Projection.lean) proves that, for a letter with $R$ occurrences and the other with $B$ occurrences, every positive half-count through $\lfloor (R+1)/(2\lfloor\sqrt B\rfloor+3)\rfloor$ occurs. One can also count pure squares of the other letter. In particular $|w|<8(T(w)+2)^2$ holds without hypotheses.
* [A268084Five.lean](A268084Five.lean) proves that when either letter occurs at most five times, each parity class of prefix counts has at most $T(w)+1$ visits. Thus both counts meet the conjectured lower bound in this case. The proof covers all lengths. It trims to an even-total subword, then combines two intervals of types at different half-counts.
* [A268084Doubled.lean](A268084Doubled.lean) gives $T(\mathrm{double}(v))\ge |v|$ whenever $v$ has at most six runs. Doubling repeats each individual letter twice.
* [A268084RunProfiles.lean](A268084RunProfiles.lean) extends this doubling result to the predicate `regular` on both letters. It also proves $|w|\le4T(w)+2$ for ordinary words with two run profiles and $|w|\le4T(w)$ under the two coverage conditions. See the exact predicates in the file.

## Checking the Lean sources

Use Lean 4.33.1 and Mathlib v4.33.1. Copy the files named below from this directory to the project root, then run the following commands there.

```bash
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for name in A268084Rigidity A268084Seven A268084Parity A268084ParityMixed A268084Five A268084Projection A268084Doubled A268084RunProfiles
do
  lake env lean -o "$name.olean" "$name.lean" || exit 1
done
lake env lean --stdin <<'LEAN'
import A268084Five
import A268084Projection
import A268084RunProfiles
#print axioms Extremal.Parity.five_bound
#print axioms Extremal.Parity.five_lower
#print axioms Extremal.Parity.six_criterion
#print axioms Extremal.Projection.projected
#print axioms Extremal.Projection.length_bound
#print axioms Extremal.Doubled.six_lower
#print axioms Extremal.Doubled.regular_lower
#print axioms Extremal.Profiles.weak
#print axioms Extremal.Profiles.sharp
LEAN
```

The expected axioms are propext, Classical.choice and Quot.sound. The new results were also checked together against the catalogue definitions with the original statement module imported in place of the local definitions. The catalogue theorem was never assumed. These files are research contributions, and do not constitute a proof of the requested exact theorem.
