# OEIS A268084 — partial results on binary abelian squares

The goal is to prove that at every length n ≥ 1 both the minimum number of distinct abelian squares and the minimum number of anagram types are floor(n/4). A type records the two letter counts in one half. The word “mixed” means that a square uses both letters. A run is a maximal block of equal letters.

**The general case remains open in this work.** These are research files on the [Left to Solve problem](https://lefttosolve.com/p/oeis-a268084/). The last theorem, `Extremal.Layers.criterion_layers`, needs an exclusion hypothesis.

## Results

| File | Scope |
| --- | --- |
| A268084Rigidity.lean | Earlier reduction, six runs, periodic words and necessary conditions on a shortest exception |
| A268084Seven.lean | Both lower bounds for all words with at most seven runs, with no limit on run lengths |
| A268084Central.lean | A shortest mixed, nonalternating exception of length 4k+3 cannot have a run at least as long as each side |
| A268084Layers.lean | Bounds from successive pairs of gaps, including a telescoping bound when the cumulative counts remain within r+1 of each other |
| A268084Eight.py | Separate Z3 check for exactly eight runs and length 4k+3 with a mixed square and at most k types |
| A268084Quadratic.py | Counterexample to counting just one group per level, with independent counts from gaps and from the definition |

The Lean results have no dependency on the Python calculations. The eight-run calculation relies on Z3 and on the mathematical encoding explained in the script. It does not establish a Lean theorem.

## Reproduce the checks

Copy the four Lean files to the root of a Lean 4.33.1 project with Mathlib v4.33.1 installed. The base file supplies the catalogue definitions. Run the commands in a Bash shell at that root.

```bash
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for name in A268084Rigidity A268084Seven A268084Central A268084Layers
do
  lake env lean -o "$name.olean" "$name.lean" || exit 1
done
lake env lean --stdin <<'LEAN'
import A268084Layers
#print axioms Extremal.seven_strict
#print axioms Extremal.seven_lower
#print axioms Extremal.no_dominant
#print axioms Extremal.Layers.aligned_bound
#print axioms Extremal.Layers.criterion_layers
LEAN
```

The expected dependencies are propext, Classical.choice and Quot.sound. The files here are standalone research modules. When adapting them to the upstream project, use its statement module in place of the duplicate catalogue definitions.

Run the Python files in their directory. Use an isolated Python environment for the solver.

```bash
python3 -m pip install z3-solver==5.5.0.0
python3 A268084Eight.py
python3 A268084Quadratic.py
```

The eight-run check should report 56 intervals, 1540 pairs and unsat. The quadratic example for n = 159 gives 35 from the restricted count versus 116 actual types, with a target of 39. The example adapts the quadratic lattice path of [Elyot Grant](https://arxiv.org/abs/1012.0524). It shows that one must account for contributions from many groups at the same level or use another source of types.
