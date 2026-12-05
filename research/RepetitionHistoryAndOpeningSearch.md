# Which parts of a chess game's history determine nonloss?

For the official Left to Solve chess rules, a side's ability to avoid defeat is determined by the current position, halfmove clock, the set of earlier positions that occurred at least twice, and whether the current position has just reached fivefold repetition. The order of the earlier moves and all earlier singleton positions can be discarded. The theorem covers both colours at every legally reached game state, including positions in which a draw may already be claimed. The value of the standard initial position remains open. [Formal statement](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt) · [Earlier four-ply result](OpeningHistoryAndCorner.md)

## Why the reduction works

Position equality follows the project's rules for piece placement, turn, castling rights and legally effective en passant. Fix a defender and mark the positions that occurred at least twice before the current position. A forcing mating attack can avoid visiting any marked position on its next move. If the defender moves there, the defender can announce a repetition claim in advance. If the attacker moves there, the defender can claim on arrival. A previously visited, playable position cannot itself be checkmate.

In the resulting clock game, one can select a mating strategy along which a rank strictly decreases at every move. It therefore avoids returning to any ancestor board on its own search path. This explains why one earlier visit to a board cannot create an additional draw for the defender along a forcing strategy. The proof treats current checkmate, current and announced claims, fivefold repetition and the 50/75-move clocks. The evaluator handles the current position separately before it applies the cycle rule. [Guarded attack](ChessRepeatGuard.lean) · [Both directions](ChessRepeatValue.lean) · [History equivalence](ChessHistorySignature.lean) · [Exact evaluator](ChessGuardedEvaluator.lean)

An executable transformation retains two representatives per marked class. Four representatives of the current class preserve an automatic fivefold draw when it applies. This transformation preserves both colours' nonloss values at the queried state. A move list can still contain different playable continuations and claim rights. A second theorem transfers a nonloss certificate when the queried board has a higher halfmove clock and additional marked positions, subject to preservation of a current automatic draw. [Trimming](ChessHistoryTrim.lean) · [Monotonicity](ChessHistoryDominanceOrder.lean) · [Related literature on graph history interaction](https://mlanthology.org/aaai/2004/kishimoto2004aaai-general/)

## From the standard starting position

| Quantity | Five half-moves | Six half-moves |
|---|---:|---:|
| Legal move sequences | 4,865,609 | 119,060,324 |
| Distinct positions before including the clock | 822,518 | 9,417,681 |
| Distinct position-and-clock pairs | 1,424,202 | 18,885,354 |
| Move sequences with a surviving repetition marker | 64 | 2,304 |
| Distinct extra cases carrying markers | 4 | 112 |
| Sufficient distinct evaluations for exact nonloss, per colour | 1,424,206 | 18,885,466 |

All 64 previously unresolved five-ply histories collapse to four representatives. The knights have returned to their starting squares once and White has played one of the four opening knight moves. Lean verifies the 64 transfers individually through the official rules. At six plies only positions from plies 0/4 or 1/5 can supply a repeated class. Of the 2,304 marked paths, 2,240 have one marker and 64 have two. In the numerical table the history since the most recent pawn move or capture suffices by the project's earlier reset theorem. [64 histories](ChessFiveKnightLoops.lean) · [Universal six-ply theorem](ChessSixPlySignature.lean)

Python and C++ agree on the entire five-ply count and on the six-ply marked paths and their distinct cases. The full six-ply position-and-clock census used a partitioned C++ enumeration with full packed-position equality. Both board-only counts agree with the published chess sequence. Every board at either depth also had an unmarked representative at its lowest observed clock. If a proof requires *all* these positions to be nonlosing for the same colour, that hardest representative suffices per board. The actual expanded Scandinavian White policy still has 306 obligations on 306 different boards. Merging this particular list again by board gives no further reduction. [Numerical audit](RepetitionEvidence.json) · [Board-count reference](https://oeis.org/A083276) · [Policy check](ComparePolicyBoards.py)

## Measured search time

The benchmark visits every five-ply opening and counts legal continuations that end in checkmate after exactly one or two additional plies. Each cached value is multiplied by its number of occurrences through repeated lookup. Both implementations count the same continuations. Each timing is the median of three single-process runs on the same machine, including the opening traversal, creation of cache keys and lookup. This is a finite tactical workload.

| Additional plies | Mating continuations | Direct evaluation | Reuse by position, clock and marker |
|---|---:|---:|---:|
| One | 10,828 | 0.977 s | 0.978 s |
| Two | 435,767 | 26.274 s | 9.005 s |

The number of leaf evaluations fell from 4,865,609 to 1,424,206. For the one-ply task, lookup absorbed the saving. For the two-ply task, reuse was about 2.92 times as fast. The full initial-position search has no measured speedup yet. [Benchmark source](OpeningMateBenchmark.cpp) · [Raw timings](RepetitionEvidence.json)

## Master games and counterexamples

The corpus contains 106 distinct complete move records from previous Lichess Masters queries about the opening, comprising 9,973 board snapshots. With history already cleared after pawn moves and captures, the snapshots contain 31,405 earlier-board entries in total. The exact transformation retains 2,236, a 92.9% reduction in entries. These are counts of stored positions summed across snapshots. They are specific to this opening-selected sample. [Per-game figures](MasterHistoryResults.json) · [Game IDs](MasterHistoryIds.txt)

* **Pletnev–Podolchenko, Minsk 2015.** The recorded result was 0–1. Black could already claim a draw by announcing 37...Qd2+. White could claim before 38.Kg1 and before 39.Kg2. The recorded 39...Qxg5 ended the opportunity for an immediate draw claim. Lean replays all 86 recorded half-moves. [Claims](ChessPletnevClaims.lean) · [Game score](https://explorer.lichess.ovh/masters/pgn/BGQVsEzI)
* **Two unplayed continuations of Fries Nielsen–Livner, 2012.** Begin at the genuine position before White's 32nd move and play the previously certified 32.Qg6+. In one continuation, 32...Kf8 33.Qh7 Kf7 34.Qg6+ Kf8 35.Qh7 Kf7 36.Qg6+ lets Black immediately claim a draw. Both colours can guarantee nonloss. In the other, 32...Kf8 33.Qh7 Re8 34.Qh8+ Kf7 35.Qh7 Rec8 36.Qg6+ gives the identical board, Black to move and the same halfmove clock of nine. White can force a win. Both 71-ply histories are proved reachable from the standard start. White actually played 32.Rxg7+ in the source game. [Both outcomes](ChessFriesRepetition.lean) · [Game score](https://explorer.lichess.ovh/masters/pgn/WcB9PmDd)
* **The fivefold flag matters.** A separate pair of 22-ply histories reaches the same board at clock 20 with the same set of twice-seen positions. One position is an optional third occurrence and White has mate in one. The other is an automatic fivefold draw. Lean checks both complete histories. [Counterexample](ChessRepeatedMateWitness.lean)

## Initial-position check and reproduction

The root theorem reduces each colour's nonloss to a Boolean cycle-pruned search. The official local checker passed lint on the standalone attempt and reached the 85,000-heartbeat kernel limit at the final target. Separate runs for White and Black each reached that limit. The current work supplies neither unconditional root guarantee. [Exact root reduction](ChessCyclePruned.lean) · [Official check](RepetitionRootCheck.json) · [Standalone attempt](CycleOpeningAttempt.lean.txt)

Use the project's pinned formal-conjectures checkout with its official chess statement installed. Set RESEARCH to the absolute path of this branch's research directory. The order file includes all previous project dependencies required by the new modules. The C++ programs take Disservin/chess-library 0.9.12's chess.hpp. The Python programs use the chess module 1.11.2. For the partitioned enumeration, supply an empty temporary directory for each depth. [Dependency order](RepetitionBuildOrder.txt)

```sh
export LEAN_PATH="$RESEARCH${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r file; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R "$RESEARCH" -o "$RESEARCH/${file%.lean}.olean" "$RESEARCH/$file" || exit 1
done < "$RESEARCH/RepetitionBuildOrder.txt"

python3 "$RESEARCH/FifthOpeningCensus.py"
python3 "$RESEARCH/SixthRepetitionCensus.py"
python3 "$RESEARCH/MasterHistoryCensus.py" /tmp/chess-master-pgn "$RESEARCH/MasterHistoryIds.txt" --download-missing
python3 "$RESEARCH/ComparePolicyBoards.py" "$RESEARCH/OpeningHistoryData.json"

c++ -O3 -std=c++17 -I"$CHESS_LIBRARY_INCLUDE" "$RESEARCH/OpeningMateBenchmark.cpp" -o /tmp/opening-mates
/tmp/opening-mates plain 2
/tmp/opening-mates cache 2
```
