# R2.H2 – Boolean reset segments and nested two-phase defences

26 December 2026 · @ipt01titus · **Partial result. R2.H2 remains open.**

Target: [R2.H2](https://lefttosolve.com/p/wp-first-move-advantage-in-chess.R2.H2).
The official hypothesis asks for Black's nonloss region from the initial
position, with its exact 11801-ply horizon. This work does not provide
that region. It continues the prior research in ChessBlackNineteen.

## 1. Clock-free Boolean certificate (Lean)

Let Z be a predicate on positions, and (F(Z)(p)=\mathrm{Segment}(Z,100,p)).
A segment is a safety game until a pawn move/capture or the fifty-move
claim: after a reset a successor must lie in Z; otherwise a quiet move
decreases the remaining segment length. At length zero the position
must still not be a Black checkmate. A no-legal-move position needs no
further move. Black chooses a legal move, White may choose every legal
move. At Black's turn at clock 99 a legal quiet move can itself justify
the announced draw claim, as in the actual `CanClaimDraw` definition.

* [Segments.lean](lean/Segments.lean): F has a unique fixed point.
  The proof uses the previously established strict irreversible
  material rank only at reset edges. Membership in any postfixed set
  (Z ⊆ F(Z)) containing the initial position suffices for **H2**,
  without using H3. A prefixed set excluding the initial position
  supplies a refutation, conditional on the accepted H3.
* [Weight.lean](lean/Weight.lean): explicit material rank, distance
  to promotion + 1 for a pawn and 1 for other men, weight 128 initially.
  It cannot increase on a legal move, and strictly decreases on a
  clock reset. This is valid even for the raw Position type.
* [Iteration.lean](lean/Iteration.lean): upper and lower Boolean
  approximations converge locally, after at most weight(p)+1 rounds.
  **129 outer rounds** suffice for the starting board, independent
  of the seed. Each round is a complete quiet segment, NOT one ply.
  This is a finite decision criterion, not a practical complexity
  estimate. H2 iff the lower (or upper) 129th iterate contains the
  initial position, conditional on H3.
* [KingSeed.lean](lean/KingSeed.lean) proves a nontrivial initial seed
  for backward safety: White has only kings and the previous legal
  White move did not expose a White king. No White mate is possible,
  even with arbitrarily many Black pieces. Castling, promotion and
  the symmetry of king attacks are checked.
* [DomainIteration.lean](lean/DomainIteration.lean) works on a closed
  valid-position domain, excluding an absorbing certified-safe seed
  from the decreasing rank requirement. A closed union of Dead and
  KingSeed can be used as the lower seed. The new
  [AcceptedRankAdapter.lean](lean/AcceptedRankAdapter.lean)
  checks the implication from the exact interface to the accepted
  H3 proof's sharper budget: **118 outer rounds** suffice with this
  seed. The adapter is conditional on the named accepted budget
  premises, rather than a second formalization of the H3 proof.

The relevant accepted H3 file is
[wp-first-move-advantage-in-chess.R2.H3.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-first-move-advantage-in-chess.R2.H3.lean).
Its premises instantiate the adapter as follows:

* V = ChessKingsPersist.Valid; initial_valid, next_valid.
* budget = ChessFacingBudget.budget; budget_initial = 120.
* monotone = ChessFacingBudget.budget_le; strict =
  ChessFacingBudget.reset_strict, with exactly the same reset condition.
* liveBudget follows from ChessFacingBudget.material_le_budget and
  ChessKingsPersist.dead_of_material_le_two: Valid and non-Dead imply
  material > 2, hence budget ≥ 3.
* B(p) = (budget(p)-3).toNat = ChessFiftyMoveRank.value.

Thus initial B = 117; domains excluding the safe seed have a strict
reset rank. The mathematical identification above uses the accepted
H3 lemmas. The adapter itself is kernel checked in the local Std
port. The composite official Mathlib import has not been run here.

A direct, shorter **two-hypothesis candidate reduction** is in
[reduction/wp-first-move-advantage-in-chess.R2.H2.R2.lean](reduction/wp-first-move-advantage-in-chess.R2.H2.R2.lean).
It uses two independent postfixed Boolean sets for resetting and quiet
first moves (16 pawn and 4 knight moves). Its main implication uses
only the official rule definitions, not H3 or the Bellman proof.
Both hypotheses are open. The official-import shape and proof are
checked against the exact standalone rules port by check-proposed.sh;
an upstream Mathlib CI acceptance is not claimed.

## 2. Two more fully covered conditional b7 event types

The prior corrected frontier after Rxb7 Rb8 Rxb8+ Nd8 had 96/99
conditional next-event types closed, under the exact observations:
White Ba4, Rb3, pawn b2, Qg4 or Qh3, and no other N/B/R/Q on b4.
The three gaps were Ba5, Nd5, and an arbitrary lower wait.

**Nd5.** For Qg4, Black plays Nf6xd5. Thereafter use the reversible
knight shuttle d5-f6 for any unchanged-core, unchanged-observation
White wait. Both phases have all non-wait events certified (100 and
98 types, respectively) and all 21 possible changed-observation
lower moves independently certified, for each of the 3 actual
arrival sources f4,c3,e3. Denials are cleared before the two-phase
proof; the proof does not assume the vacated source stays empty.
For Qh3, all three exact sources were replayed with c7-c6 and the
earlier corrected Watch proof, including arbitrary waits.

**Ba5.** Simply shuttling Nf6-d5 then back left Rxd8+ in the first
phase and Bxc7 in the second phase. The new defence is Nf6-d5 and
then **Rh8-g8**, keeping Nd5. For the Rxd8+ branch a nested
certificate plays Kxd8 and uses the reversible Kd8-c8 shuttle.
Both queens' complete adaptive pair searches PASS, including
all changed observations, no cuts. All 3 actual bishop sources
(c3,d2,e1) have the same aftermath when denials are relaxed.
The former Nf6-return strategy remains OPEN; it is not asserted
to lose.

[PairClosure.lean](lean/PairClosure.lean) proves an abstract composition
rule in the real chess rules for these two-phase certificates:
the unchanged move may return to the other phase at the same budgets,
whereas other events need independently established continuations
(possibly nested pairs with lower budgets). The theorem quantifies over
every finite number of rounds, so it has no bound on lower waits.
It also checks absence of mate on the final charged move.
The recursive C++ checks have not been fully formalized in Lean.

[PairAudit.log](logs/PairAudit.log) independently verifies the actual
sources, full event coverage for the explicit Nd5 pairs, the
changed-observation cases, all main and nested shuttle moves, and
1902 single potential exterior-attacker safety checks. The old
[PriorNd8Audit.log](logs/PriorNd8Audit.log) reproduces the previous
96/99 baseline with 2094 checks. New result: **98/99** event types
closed for both observed queens. This is a conditional, local
certificate only; it is NOT 98/99 of all chess positions or of H2.
The immediate unbounded wait event is still unresolved as a whole.
Its changed-observation variants have been partially closed: 9/21
for Qg4 and 9/18 for Qh3 (root-changed-partial logs). The
unchanged-observation wait is still open; incomplete root-pair
experiments are not certificates.

The positive runs use MANY_INTRUDERS, INJECTIVE_COVER, and
**NO_LAST_PRUNE**, never the erroneous old last-target pruning.
The coinductive closed-graph experiments and external-material
partition experiments were incomplete and are not used in the
positive coverage count. See logs/experiments for selected diagnostics.
Historical 25/26 late capture-class and 84773/85020 early-history
numbers from older rounds are provisional wherever dependent on
the old observer pruning, until revalidated. We do NOT assert 26/26.

## 3. Concrete, reachable test coverage

The deterministic generator creates 619 distinct legal boards under
the preceding black setup and shuttle (360 varied lower walks):
353 immediately after ...Nd8 with four upper landings and two upper
captures remaining; 266 after immediate Ba5/Nd5 with three upper
landings and two upper captures remaining. Each history starts at
the standard initial board. The SHA256 of each history, full FEN and
budgets are recorded in [samples.tsv](logs/samples.tsv).

The exact full-board solver from ChessBlackNineteen (with every legal
Black response available, all allowed White moves, draws ignored)
proves:
| further White lower destinations | positions | SAFE | UNKNOWN |
| --- | ---: | ---: | ---: |
| 0 | 619 | 619 | 0 |
| 1 | 619 | 619 | 0 |
| 2 (only immediate Ba5/Nd5 positions) | 266 | 218 | 48 |

At W=1, 91 initial UNKNOWN results became SAFE after raising the cap
from 1.5M to 10M. The independent Python audit reproduces all 619
histories, validates FEN and budget counters, and checks the witnessed
first Black moves. It also compares C++ legal moves and resulting
board, castling-right and en-passant states against python-chess at
1857 sampled positions and 61616 legal transitions. This is not an
independent reexecution of all deeper minimax nodes. No forced mate
found in these concrete tests; no general nonloss implication from
sampling alone. See [SampleAudit.log](logs/SampleAudit.log).

## 4. Replay

From the common research directory, with Lean 4.33.1 (Std), C++20 and
python-chess 1.11.2 installed:

```bash
bash ChessBlackTwenty/check-lean.sh
bash ChessBlackTwenty/check-proposed.sh
bash ChessBlackTwenty/replay-pairs.sh
python ChessBlackTwenty/audit_pairs.py
python ChessBlackTwenty/audit_samples.py
bash ChessBlackTwenty/replay-samples.sh
cd ChessBlackTwenty && sha256sum -c SHA256SUMS
```

All examples, proof source and logs are research artifacts, not a
claim that the two proposed hypotheses, or R2.H2 itself, have been
solved or merged. No broad account access was requested.
