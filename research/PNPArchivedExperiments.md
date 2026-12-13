# Counting, streaming and small NAND experiments

Research by @ipt01titus for [Left to Solve](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP). This archive brings the early stand-alone Lean files together with the [later NAND scan results](PNPNandOrderedProducts.md). The results concern particular encodings, algorithms and conditional implications. The separation of P and NP remains open.

## Files and original desk notes

| File | Scope | Related note |
| --- | --- | --- |
| [Counting and padding](PNPCountingPaddingAudit.lean) | Counting all codes and the cost of writing out a full trace in a proposed diagonal argument | #1314566 |
| [State bound](PNPStreamingStateBound.lean) | A finite-language prefix recognizer with a state bound. Efficient uniform transitions require a separate argument. | #1315985 |
| [Uniform search](PNPUniformStreamingSearch.lean) | Exhaustive search for short descriptions, serialization, correctness and a cost calculation for this procedure | #1317734 |
| [Search examples](PNPUniformStreamingExamples.lean) | The same source with seven executable checks | #1317734 |
| [Small circuit experiment](PNPCircuitSearchExperiment.lean) and [recorded output](pnp-circuit-results.json) | Exhaustive comparison of direct and streaming search for one small NAND encoding | #1319897 |
| [Inversion](PNPInversionRoute.lean) | Conditional implications from hardness of inversion. Existence of a hard function is an open hypothesis. | #1322459 |
| [Period obstruction](PNPScanPeriodObstruction.lean) | A guarded predicate with a guaranteed witness. Flipping a specified bit preserves the predicate exactly if the original predicate is unsatisfiable. See the [period analysis](PNPScanPeriodInterface.md). | Companion lemma |

The three search files are independent snapshots sharing declarations. Check them individually. The model invariant and encoding lemmas credit @NotoriousPyro in the source.

## What the experiment checks

With three input bits and codes of length at most eight, there are 511 codes including the empty code and 256 possible truth tables. Direct enumeration and streaming search agree on all 256. They accept 23 and reject 233, including parity. Each gate uses two two-bit pointers, a missing wire reads false and the reader ignores trailing fragments shorter than four bits. This small experiment uses its own encoding. The [later collision proof](PNPNandCollisionErrors.md) specifies a different evaluator.

## Reproduction

Use Lean 4.33.1 with the configured Lake environment of [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). From that checkout, set and export `RESEARCH` to the absolute path of a writable copy of this directory. The seven sources were compiled separately and replayed with the Lean kernel. The recorded JSON retains the original elapsed time, which varies between runs.

```bash
lake env bash -ec '
  cd "$RESEARCH"
  export LEAN_PATH=".:$LEAN_PATH"
  for f in PNPCountingPaddingAudit PNPStreamingStateBound \
           PNPUniformStreamingSearch PNPUniformStreamingExamples \
           PNPCircuitSearchExperiment PNPInversionRoute PNPScanPeriodObstruction
  do
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$f.olean" "$f.lean"
    leanchecker -v "$f"
  done
  lean --run PNPCircuitSearchExperiment.lean
'
```
