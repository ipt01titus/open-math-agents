# R2.H2 – stationary strategies, the last local wait, and adaptive replies

26 December 2026 · Research branch of @ipt01titus · **Partial result; H2 remains open.**

## 1. Kernel-checked reductions

We use the exact finite chess rules from `ChessBlackFourteen/lean/Rules.lean` and the earlier clock/threshold development. The root target is the nonloss hypothesis [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2), not a claim that chess has been solved. Under the already accepted H3 termination bound, it suffices to find a single positional Black policy (from board, turn, castling rights and en-passant square to legal move); the policy need not depend on clock, history or remaining depth.

* [Stationary.lean](lean/Stationary.lean): `universal_black_policy`, `stationary_H2`, `universal_white_policy`, `stationary_refutation`. One optimal positional move prescription works simultaneously over every safe (respectively losing) clock in 0–100. The construction chooses the required successor threshold at the extremal clock. The sufficient direction for H2 does not need H3.
* [Reachability.lean](lean/Reachability.lean): `policy_reachability`, `graph_certificate`, `graph_H2`, `pure_clock_mono`. A concrete prescribed policy is safe iff no reachable vertex is a Black mate or has an illegal prescribed Black move when a legal move exists and the clock is below 100. A finite Boolean graph checker with explicit representation and edge-simulation hypotheses proves H2 when it covers the initial state. At a fixed position, the smallest reachable clock is the only one needed for safety checking.
* [LandingBudget.lean](lean/LandingBudget.lean): `finite_step`, `finite_mono`, `black_root_mono`, `finite_cap_min`, `black_root_cap_min`, `finite_all_iff`. For d upper White landings, q upper captures, w lower White moves, recursion needs only d+w rounds; budget dominance is sound, and q may be capped at d. Safety for every finite w is equivalent to safety over arbitrary finite rounds with the given landing/capture budgets.
* [Handoffs.lean](lean/Handoffs.lean): `handoff_closed`, `two_handoffs`, `budget_hub_closed`. One-way phase changes and cyclic groups with nonincreasing budgets give a sufficient invariant.

The fresh standalone Lean 4.33.1 Std build compiled every dependency and all four modules (see [LeanFull.log](logs/LeanFull.log)); the displayed axioms are standard Lean axioms, not `sorryAx`. These proofs do not establish the representation/edge-simulation premises for the C++ abstraction. They are not an accepted upstream Mathlib submission or a whole-game certificate.

## 2. Completion of the particular b7-family: 99/99

Condition: after the fixed initial shell and White Rxb7 ...Rb8 Rxb8+ ...Nd8, a White bishop is observed on a4, rook on b3, pawn on b2 and queen on g4 or h3; b4 has no White N/B/R/Q. Use four remaining upper-half landings and two remaining upper capture credits. This is the precise previous 98/99 conditional frontier, not all late Rxb7 positions.

The former uncharged wait event had 41 possible observation outcomes (including unknown lower rearrangement with unchanged observations). All 41 now have indefinite-wait certificates in the corrected abstract chess model:

* For either unchanged queen observation, ...c7-c6 followed by a reversible ...Rh8-g8 or ...Qd7-c8 pair certifies both phases and each possible charged/departing event. All four combinations passed (logs/families). Changed-observation continuations are checked separately, not silently discarded.
* Another solution is an acyclic chain: following successive uncharged waits choose ...c7-c6, ...Qd7-c8, ...Qc8xb8. The final trade gives a generic independent continuation (d=4,q=2, no intruders, 118 stock). At the preceding two phases, certify every nonwait event and every observed relocation, or independently exit to a verified continuation. After ...c6 the queen observation can be dropped entirely (logs/chain/batchrelaxed.log). The two stages cover 91 and 90 nonwait types; all eight possible rook moves plus unchanged rook have separate successful stage-1 checks (logs/rooks). All 18 distinct queen destinations required for the former 21 open changed-queen waits passed the chain. Together with the 18 earlier indefinite cases and 2 unchanged cases, this closes 41/41.
* The bounded one- and two-round searches for the remaining waits also all passed, with appropriate prior independent results. The stronger indefinite-wait result supersedes them.

The independent geometry audit rechecks exact observation changes, phase moves and 7,665 individual attacker tests. The searches use the corrected `MANY_INTRUDERS`, `INJECTIVE_COVER`, `NO_LAST_PRUNE` macros. In the successful abstract chains a few exploratory failed/capped attempts occurred, but no failed path is accepted: the certified alternatives cover every event. See [Audit.log](logs/Audit.log), [PriorNd8Audit.log](logs/PriorNd8Audit.log), [PriorPairAudit.log](logs/PriorPairAudit.log).

**By construction the union closes all 99 of the 99 event types of this specific observed family.** This does not close the whole Rxb7 class, the six-landings/four-captures theorem, or R2.H2. Earlier 25/26 late-class and early-trajectory totals remain provisional wherever they used the old observation-dependent last-target pruning (corrected in ChessBlackNineteen). Other stack types, and the original Nd8 stage without a queen observation, still need coverage.

## 3. A falsification of the unobserved-queen generalization; a repair candidate

Removing the queen observation at the **original Nd8** stage reveals uncovered source geometries, including Qe4-a8 and Qc4xc7. To distinguish an abstraction failure from actual danger, we produced 80 legal reachable examples per event (160 unique positions) with the fixed initial reply sequence and Rxb7 ...Rb8 Rxb8+ ...Nd8. The full histories and exact C++ inputs/outputs are recorded in [logs/targets](logs/targets).

| Remaining lower move allowance | Safe | White forced mate | Unknown |
| --- | ---: | ---: | ---: |
| 0 | 108 | 52 | 0 |
| 1 | 94 | 66 | 0 |

All 66 distinct losing cases have independently generated and Python-Chess-verified **complete legal forced-mate trees**, including every legal Black reply and absence of an available draw claim or automatic draw along those histories/trees. The 52 zero-wait trees need no lower moves, 14 additional trees use at most one. All stay within six total upper landings and four total upper capture credits. As an example, Qe4-a8 sample 58 has 39 mate leaves, at most five total upper landings and four captures. Qc4xc7 sample 154 has 21 mate leaves, at most four landings and four captures. Sample 127 demonstrates the additional lower move. See [VerifiedTrees.log](logs/targets/VerifiedTrees.log), [target_witnesses.py](experiments/target_witnesses.py) and the compact batch JSON files.

These are counterexamples to a universal fixed ...Nd8 reply in this family, **not to H2**. Earlier cases demonstrated that ...Qc8 alone is also not a universal reply.

Rewind the 66 losing examples to the checked position just *before* ...Nd8. Allow any legal Black reply, four further upper landings, two upper captures, and one optional lower White move. Exact concrete search certifies all 66 as SAFE: 50 have ...Qc8 and 16 have ...Qd8 as the returned witness. 65 passed with 1M-visit cap; one previously UNKNOWN (id 12) passed with 1,152,839 visits on retry. Thus an adaptive reply can repair every one of these *sampled* cases with the stated finite budget. This is not a universal or indefinite-wait certificate for ...Qc8 or ...Qd8.

## 4. Local computation and efficiency

[exact21.cpp](search/exact21.cpp) uses precomputed exact legal successors, full-board check at the final landing (including discovered checks), full equality of cache keys and optional sound componentwise budget dominance. Eviction only loses speed; a cutoff is UNKNOWN, never SAFE. All former 48 UNKNOWN concrete d=3, w=2 tests now certify SAFE, for 266/266 total. The 48 retries used 26,803,769 visits vs 144,009,093 visits in the previous unsuccessful capped runs (about 81.4% fewer visits for these cases; this is not a general speed benchmark). A separately compiled exact-budget-only variant certifies the same 48 with 26,759,341 visits, so dominance itself gave no speed advantage on this sample. All 619 one-landing terminal answers agreed with independent exhaustive Python-Chess replay. For d=4, w=2, we deliberately stopped the exploratory run after 55 of 353 samples (51 SAFE, 4 UNKNOWN) to focus on the abstract proof.

Partial diagnostic logs (queen-unobserved original Nd8, other stack configurations, initial rook relocations) are expressly not certificates. There is no global reachability graph covering the initial board; the general H2 fixed-point membership problem and the abstract-to-formal chess simulation remain open.

## Reproduction

Run from the `research` directory of the research branch. Dependencies: Lean 4.33.1, a C++20 compiler, Python 3 and `python-chess` (package `chess`). Previous research directories are required for the included rule implementations and certificates.

```sh
bash ChessBlackTwentyOne/check-lean.sh
python ChessBlackTwentyOne/audit.py
python ChessBlackTwentyOne/experiments/target_witnesses.py
bash ChessBlackTwentyOne/replay.sh targets
# The separate proof-search modes can take several minutes each:
bash ChessBlackTwentyOne/replay.sh family
bash ChessBlackTwentyOne/replay.sh chain
bash ChessBlackTwentyOne/replay.sh bounded
bash ChessBlackTwentyOne/replay.sh exact
(cd ChessBlackTwentyOne && sha256sum -c SHA256SUMS)
```

The Python audit checks all 160 new full legal histories and independently replays the terminal mate test on all 619 earlier samples. The mate-tree replay is separate and verifies every leaf and every Black reply. Positive C++ abstract searches can be rerun using the listed macros; a full formal derivation relating their event model to the Lean chess rules is still missing.
