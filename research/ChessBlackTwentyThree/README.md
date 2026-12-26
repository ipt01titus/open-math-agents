# R2.H2 — repair the Qd8 waiting continuation, with indexed exact certificates

26 December 2026. **Partial research, not a proof or disproof of H2.**
This continues [ChessBlackTwentyTwo](../ChessBlackTwentyTwo). The actual
[H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2)
requires a Black nonloss region containing the initial game at rank 11801.
Positively classifying a bounded landing/capture/wait family is not that
obligation, nor does a forced mate against a chosen Black reply refute H2.

## 1. New exact Lean certificate checkers

Five new checked mathematical developments use the earlier exact-rule
Lean model (not the approximate upper-half C++ engine).

* [FiniteCertificates.lean](lean/FiniteCertificates.lean):
  `finCertificate` proves finite-budget safety from a supplied graph.
  Each legal White move within the budget must have a certified safe
  response, or be a verified nonlosing terminal position. Child references
  are array indices, with exact entire position equality and budget
  dominance rechecked. Index or hash equality alone is never trusted.
* [UnlimitedCertificates.lean](lean/UnlimitedCertificates.lean):
  `unlimitedCertificate` gives **AllRounds**, without any bound on the
  number of lower-half moves. This is a genuine invariant proof allowing
  closed cycles, not an extrapolation from finite wait counts. The
  logic checks all legal White moves within the landing/capture budget.
* [ClockCertificates.lean](lean/ClockCertificates.lean):
  `clockIndexed_H2` proves the local exact-rule H2 from a closed indexed
  graph covering the initial game at clock zero. It imposes no
  landing/capture/wait restriction. It verifies every legal White move,
  a legal Black reply (unless there is no move), no Black mate, full
  successor identities, and the halfmove-clock inequality. This is a
  scalable alternative to scanning the entire list of rows on each edge.
  The existence of such a graph from the initial position remains open.
  This is in the existing local model, not an upstream OMA.solution.
* [TradeMate.lean](lean/TradeMate.lean):
  `trade_mate` proves mate in the terminal Qb5 position of the tactic
  below, **for arbitrary additional White pieces in the lower half**,
  subject to the given board observations (including Rb3, empty b4,
  the exact upper board and no en-passant square). No lower-square
  enumeration is needed for unknown White pieces. An adjacent queen
  check cannot be interposed; no non-king Black piece can take the queen;
  king escapes and Kxb5 are excluded by the queen or rook.
* [CertificateIO.lean](lean/CertificateIO.lean) and
  [ReplayPositive.lean](lean/ReplayPositive.lean) decode an untrusted
  certificate and check the independent expected root.

Lean 4.33.1 checked the soundness theorems with only the usual axioms
propext, Classical.choice, Quot.sound (no sorryAx). In addition an actual
positive graph for previous **broad position ID 375**, with remaining
budgets D=4, C=2, W=0, was extracted using full move enumeration. Its
[431 rows and 506 replies](logs/PositiveCertificate.txt) were checked
independently with the actual formal rules in [Lean](logs/PositiveReplay.log).
The general soundness theorem is a kernel proof; the concrete graph and
mate-tree replays are executable Lean verification, not asserted
kernel-normalized equalities or upstream submissions.

## 2. Failure of an automatic ...Qxb8 trade

Use previous legal positions immediately after Rxb7 ...Rb8 Rxb8+ ...Qd8,
where two of six upper-half landings and two of four upper-half capture
landings have already been spent. D=4 and C=2 remain. W counts further
White moves landing in the lower half. At each previous root enumerate
every legal White lower-to-lower move (unchanged upper core). Then play
...Qd8xb8. There were no excluded terminal/claimable-draw or illegal
trade cases in these three families.

| Previous Qd8 roots | First lower moves tested | SAFE, W=0 | WIN, W=0 |
| --- | ---: | ---: | ---: |
| 66 critical fixed roots | 1209 | 1170 | 39 |
| 353 broad roots | 7464 | 7453 | 11 |
| 405 varied roots | 8463 | 8415 | 48 |
| Total | 17136 | 17038 | 98 |

All 17136 tests finished without cutoffs. The 1170 SAFE cases of the
first family remained SAFE at W=1 (275,643,506 visits, no cuts).
These are exhaustive over the first lower moves of the archived sample
roots, **not** an exhaustive set of legally reachable chess states.

The 39 critical failures all follow Qc4-b4. The trade can be refuted by
Qb4xb8+, with the complete mate tree

```
... Qd8xb8
Qb4xb8+   Kd7     B(a4)xc6+ Kxc6 Qb8-b5#
          B(e6)c8 Qb8xc8#
```

This reaches mate by the fifth upper landing/fourth capture. Across
the three families, 87 of the direct-trade witnesses begin Qb4xb8;
11 instead begin a rook capture on b8 (including a rook on b4 in one
case). The counterexamples show why merely erasing the white b8 rook,
or observing the queen before rather than after a lower move, is
insufficient.

## 3. Complete alternative Black replies at all 98 failures

Every legal Black reply at each refuted trade parent was enumerated and
tested at W=0:

| Family | Legal replies | SAFE | WIN |
| --- | ---: | ---: | ---: |
| Critical | 939 | 861 | 78 |
| Broad | 254 | 161 | 93 |
| Varied | 1129 | 1032 | 97 |
| Total | 2322 | 2054 | 268 |

All 268 losing fixed replies have complete independently reconstructed
mate trees, with legal prefix histories, all Black defences, no prior
Black draw claims, correct landing/capture budgets, and actual mate at
every leaf verified by python-chess. All 268 also pass the exact-rule
`whiteAttackCheck` in Lean, in addition to the 59 redundant replays of
the direct trade positions in the latter two families (327 replays in
[LeanTraces.log](logs/LeanTraces.log)).

A useful single common repair is **B(e6)-c8, not Qd8-c8**. It is legal
and SAFE at W=0 and W=1 in all 98 exceptional parents. Other common
W=0 repairs exist, so the counterexamples are not counterexamples to H2.
For the 39 critical parents both B(e6)xb3 and Qd8-c8 are also SAFE at
W=2 (78/78, 687,041,701 visits without cuts). Qd8-c8 does not work
universally across the enlarged sample: it is WIN in 8 of the other
59 parents at W=0.

Further W=2 Bc8 and W=3 Qd8 runs are deliberately archived as *partial*,
with completed case values and cuts in [summary.json](logs/summary.json).
The W=3 tests apply to the original 66 roots before the first lower
move. No UNKNOWN or unprocessed case is counted as positive. Final upload supplement: 81/98 Bc8 W=2 SAFE, 17 UNKNOWN; 32/66 Qd8 W=3 SAFE, 28 UNKNOWN, 6 unprocessed. Raw solver
visit counts omit warm-up searches, and are not time or token estimates.

## 4. Conditional abstract frontier

The corrected abstract engine (MANY_INTRUDERS, INJECTIVE_COVER,
NO_LAST_PRUNE) still gives useful local indications beyond any finite
wait horizon. They are **not** Lean simulations of the engine, and must
not be combined with the exact replays as if they were a complete proof.

After the Qd8xb8 trade, with observed white Pb2, Ba4 and Rb3, and queen
not b4:

* There are 85 nonwait event types. Generic checks handle 81; four are
  open (Q/R to b8, Q to c6, N to f6).
* With these observations, all 8 source cases of Qxc6 and both source
  cases of Nxf6 pass. Geometry excludes Qxb8, and Rxb8 has only source
  b3. The unrestricted subsequent unchanged-core waiting handoff
  ...Qb8-d8 passes with no cuts (`trade_cover23.cpp`).
* After Rb3xb8, refine by the remaining queen on each of 28 admissible
  lower squares or absent. 27 of these 29 classes pass; **g4 and h3
  stay OPEN**, including the tier-1 retry. All are conditional
  corrected-abstract-engine checks; no general class closure for
  earlier Qd8 states is asserted. The new broad concrete refutations
  in fact contain these two queen placements.
* Other lower moves can relocate the observed rook, bishop, pawn, or
  queen. The fixed assumptions do not cover those moves. New
  B(e6)-c8 generic probes do not establish an unbounded strategy.
  Incomplete diagnostic logs are not decisive outcomes.

## 5. Reproduction and limits

From this directory, with Python 3 + python-chess 1.11.2, Lean 4.33.1
and GCC C++20. All seeds are the archived full legal histories in
ChessBlackTwentyTwo; deterministic regeneration checks SHA-256 of exact
record files. Per-case results are compact TSV files rather than
duplicated prefix histories.

```sh
python audit.py
./check-lean.sh
python replay.py                       # complete new W0 case families
JOBS=3 python replay.py trade1 common1  # completed W1 claims
JOBS=3 python replay.py repair2 common2 w3  # longer, decisive archived cases only
```

The exact C++ solver shares the prior move generator and cutoff logic.
The new version uses checked move-order hints only; it does not treat an
approximate core state as a transposition or as a proof. Its SAFE
outputs ignore draws conservatively. Negative witnesses are separately
checked with actual draw/history handling. For the abstract diagnostic
executables use the previous three corrected compile flags and include
paths (see the previous study's build procedure); all event/partition
outputs are retained in logs/abstract. The initial candidate effort was
bounded, so an OPEN can reflect failure of the strategy language rather
than an actual refutation.

Next: extract an unlimited indexed certificate instead of increasing W
indefinitely; use observations after each lower move, in particular
queen b4 and rook b4/g4/h3 constructions. The unbounded Qd8 handoff from
all original roots, all earlier first-capture/noncapture classes,
and the complete initial-position H2 clock graph are still missing.
The earlier provisional 25/26 late-first-capture tally is not upgraded.

