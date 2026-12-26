# R2.H2 — independently checkable concrete graphs and the Qd8 defence

26 December 2026 · @ipt01titus · Research continuation of [ChessBlackTwentyOne](../ChessBlackTwentyOne). Target: [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2).

**Status: H2 is open.** There is no complete closed graph containing the initial chess position and no counterexample to H2. This work adds a sufficient, executable certificate format and a conditional equivalence, kernel proofs of local refutations, independent exact-rule replay of tactic trees, and a much stronger *finite-budget* Qd8 candidate. Neither the old 99/99 conditional event count nor a count of concrete samples is a percentage of the entire problem.

## 1. Concrete Lean certificate — remove the engine from the trusted base

The modules use the chess definitions in the repository's existing standalone Rules/Decisions port of R2, not a new game or a different move budget. Lean 4.33.1. All named transfer and soundness theorems below are kernel checked; their axiom reports contain only standard Lean axioms (propext, Classical.choice, Quot.sound as applicable).

* [ExactMoves](lean/ExactMoves.lean): executable candidate enumeration, including all promotion choices. `mem_legalMoves` proves that its filtered list contains a move iff the formal `Legal` predicate holds. No engine geometry is assumed.
* [FiniteChecker](lean/FiniteChecker.lean): `whiteB_iff`, `finiteB_iff`, `blackRootB_iff` prove equivalence of Boolean minimax to the earlier exact budget propositions. With remaining upper-half landings d, capture landings q, lower-half moves w, d+w bounds the number of White rounds. The terminal after the last allowed landing still checks for Black mate. Budget dominance is proved componentwise.
* [ClosedGraphs](lean/ClosedGraphs.lean): exact position equality, including turn, castling rights and en passant; row coverage for a minimum fifty-move clock. A row is checked for non-mate and local closure, universal in legal White moves and existential in legal Black moves where a move exists. For a clock of at least 100 the row needs only non-mate. Larger clocks dominate smaller ones; termination is not assumed for the cyclic graph.
  
  The proved theorem `concrete_graph_H2 rows good root` concludes H2 of the standalone port **without H3** when both `clockGraphB rows = true` and `clockCoverB rows initial.pos 0 = true`. The latter requires an actual initial-position certificate.
  `landingGraph_sound` is a separate graph checker for the all-rounds landing/capture property, including arbitrarily many lower-half White moves. It does not impose a finite wait horizon. Both checkers use the formal legal move enumeration and full equality, not a C++ hash.
* [ConcreteEquivalence](lean/ConcreteEquivalence.lean): prove every position occurs in an explicit finite enumeration (all 64-square boards, flags, turn, en passant), then prove that the maximal safety threshold induces a checked row list. `concrete_graph_iff (bounds : H3)` proves H2 iff such a concrete closed clock graph exists, conditional on H3 **for the converse only**. The all-positions enumeration is for the existence proof, not a feasible algorithm.
* [GraphExamples](lean/GraphExamples.lean): six-row king-only clock graph, with actual kernel proof `clock_demo_safe`; 64-row king-only landing graph with successful executable check and unlimited lower moves. Neither is the initial chess position.
* [MateChecker](lean/MateChecker.lean) and [WhiteAttack](lean/WhiteAttack.lean): compact existential White attack / universal Black reply certificates. `mateCheck_sound` and `whiteAttack_sound` prove that a successfully checked tree refutes the corresponding finite safety proposition. These check each branch by the exact formal legal move predicate, charges and actual checkmate. A supplied incomplete branch list does not pass.
* [StackRefute](lean/StackRefute.lean): transfers the existing geometric stacked-rook mate lemma to exact finite budgets. The 66 theorems in `lean/samples/StackSamples*.lean` are individual kernel proofs, not native computation axioms.

The sample files `MateSamples*.lean` and `Qc8Samples*.lean` use executable **#eval** replay, not assertions that the kernel normalized every concrete tactic tree. All 82 return true, and the general checker soundness is kernel proved. An attempt to normalize an entire larger Nd8 tree with `by decide` was too slow (240-second limit); that unfinished test is not a theorem and is excluded from the build. The six-row clock example and the 66 immediate-mate proofs really do use kernel-checkable proofs. See [LeanTheorems.log](logs/LeanTheorems.log), [Nd8LeanReplay.log](logs/Nd8LeanReplay.log), [Qc8LeanReplay.log](logs/Qc8LeanReplay.log), [Nxb8LeanProofs.log](logs/Nxb8LeanProofs.log).

## 2. All 66 previous Nd8 counterexamples repaired through W=2

Take the 66 legal histories from the previous study where choosing ...Nd8 admits a White forced mate with at most one additional lower-half White move. Rewind to the immediately preceding Black decision after White Rxb8+. There have been exactly two upper-half landings, both captures; the remaining budgets are d=4, q=2. W counts additional lower-half White moves from the test root, not all moves in the preparation history.

The first run with a 4M node cap and W=2 returned 2 SAFE and 64 UNKNOWN. A two-way exact-key transposition table, cache-based move ordering, and warm-up at smaller W help reuse proven results; larger node caps also matter. With 16M and then 25M caps the remaining 64 are now SAFE. No successful final run has a cutoff. The winning safety decisions chose ...Qc8 in 50 and ...Qd8 in 16, with 461,952,947 total successful final-round node visits (excluding warm-ups and failed attempts). This is not a speedup benchmark with equal resources.

The independent conservative configuration `-DFULL_CHECK_ENUM` of the same solver disables the last-landing check candidate optimization and enumerates every move. It reproduced all 66 SAFE values (465,417,295 visits, no cuts, 30M cap per case). This is a differential check, not an independent C++ chess engine or a Lean simulation proof. Its other optimizations and move generator are shared.

The optimized checking candidate filter includes direct attacks, vacating *any* king ray (discovered checks), en passant/castling/promotion and full enumeration when Black is already checked. Every candidate uses mover legality and the resulting full board to verify actual mate. This is different from the older unsound observation-dependent last-target pruning: we explicitly do not reassert old provisional broad totals.

## 3. Complete legal reply comparison; prefer Qd8

Every one of these 66 Black decision roots has **exactly** the four legal replies Nxb8, Nd8, Qc8, Qd8. We tested fixed versions of the other three replies (198 positions; [fixed.log](logs/fixed.log)), and combined with the previous Nd8 witnesses.

| Fixed reply | W=0 | W=1 | W=2 |
| --- | ---: | ---: | ---: |
| ...Nxb8 | 66 WIN | 66 WIN | losing by monotonicity |
| ...Nd8 | 52 WIN, 14 not certified WIN at W=0 by the selected witnesses | 66 WIN | losing by monotonicity |
| ...Qc8 | 16 WIN, 50 SAFE | 16 WIN, 50 SAFE | not fully classified |
| ...Qd8 | 66 SAFE | 66 SAFE | 66 SAFE |

SAFE means Black can avoid mate within the indicated remaining budgets, WIN means a White forced mate against every legal Black reply. For Nd8 the selected losing witnesses use different post-attack budgets; the table uses previous whole forced-tree bounds, not a complete new W=0 classification of the fixed reply. No claim is made about already unreachable/drawn histories.

* Nxb8: White Rb3xb8 is immediate legal mate in all 66, with 66 individual Lean proofs.
* Nd8: all 66 previous complete mate trees independently replay against the actual Lean chess rules, including discovery moves. Those witness data and exact prefix histories are in ChessBlackTwentyOne/logs/targets. The previous Python replay checked draw options.
* Qc8: all 16 WIN positions admit a complete legal tree beginning Qxc6+. The independently reconstructed trees include every Black defence, have ten nodes each, and reach mate within five total upper landings and four captures. Python-chess checked legality, capture/landing charges and Black draw claims. All 16 pass the new `whiteAttackCheck` in Lean. See [Qc8Witnesses.json](logs/Qc8Witnesses.json) and [Qc8TreeAudit.log](logs/Qc8TreeAudit.log).
* Qd8: all 66 fixed-reply tests are SAFE even at W=2 (488,934,349 visits without cuts, [qd8w2.log](logs/qd8w2.log)). Unlike the adaptive repair result, this is a **single common Black response** to the first decision in the sample family. Later Black moves are still adaptive.

## 4. Broader legal sampling

1. Rewind all 353 previous Nd8 root positions with the observed queen on g4 or h3, choose ...Qd8 instead. These 353 legal positions are SAFE at both W=0 and W=1.
2. Vary the exterior White pieces by legal lower-half preparations before Rxb7 Rb8 Rxb8+ Qd8. The generator attempts each of the 28 lower squares not occupied by the four fixed observations. It obtained 15 distinct boards on each of 27 queen squares, total 405, no a3 example. Failure to generate a3 is not a proof of impossibility. All 405 are SAFE at both W=0 and W=1. These are exploratory samples (not an exhaustive queen-position class or independently sampled statistically representative boards).

At W=1 the 758 broader cases used 184,673,864 node visits, without cuts. All 956 new histories (198 fixed, 353 broad, 405 varied) have been independently audited from the initial position, legal at every step and without earlier accepted/claimable Black draws. [Audit.log](logs/Audit.log) and [audit.py](audit.py) record that verification. TSV files in [logs/records](logs/records) preserve every exact FEN, ID, budget and full UCI history.

## 5. Unbounded part — still missing

A direct generic Qxb8 trade from either new queen reply failed to give a complete abstract proof. The generic Qb8-c8 subsequent wait handoff passed, but the unknown-queen nonwait coverage is open. The old c6 → Qc8 → Qxb8 chain independently passed on the first uncharged move after Nd8 with rook observed on b4, bishop a4 and pawn b2, **no queen observation**. Removing the rook observation, or moving the observed rook to the other possible files, did not give a fully verified universal result (some tests were capped or ended unfinished). The logs in [Diagnostics.log](logs/Diagnostics.log) distinguish final PASS/OPEN from incomplete diagnostic runs. These are conditional corrected-abstract-engine computations, not formal Lean closure of all original Nd8 states.

The prior 99/99 conditional event types remain closed for the specifically observed g4/h3 family. New Qd8 results do not prove all Rxb7 states, all 26 late first-capture classes, the general six-landing/four-capture result, or H2. Earlier 25/26 totals remain provisional wherever they involved the superseded pruning. The exact missing task is to lift Qd8 to an all-rounds closed landing graph or a verified abstraction covering the arbitrary exterior White pieces, including all unlimited waits, then connect it to all initial-position first-capture and noncapture classes. Even successful local Qd8 closure alone would not prove H2.

## 6. Reproduction

Run from the study directory (dependencies: the earlier sibling studies, Python 3 + python-chess, GCC supporting C++20 and Lean 4.33.1):

```sh
python audit.py
./check-lean.sh
python replay.py broad varied        # fast exact early-horizon replay
JOBS=4 python replay.py              # all decisive new C++ results, longer
```

The check script builds the full Lean dependency chain in a temporary directory, including concrete sample proofs and computations. `replay.py` reconstructs the original processing groups directly from the archived histories and logs. Allow sufficient memory (the exact solver has a large transposition table per process). Optional run names w2, warm2, warm2more, full2, qd8w2, fixed, broad1, varied1 are supported. It checks all originally decisive values without accepting a cutoff, not exact equality of runtime. The Python experiment scripts generate the input families and tactic trees; the archive uses their actual outputs rather than relying on rerandomization. Diagnostic C++ programs need the corrected abstract build flags MANY_INTRUDERS, INJECTIVE_COVER, NO_LAST_PRUNE and include paths to the previous studies (see the previous replay.sh).

These results are research evidence, and no incomplete OMA.solution is submitted upstream.
