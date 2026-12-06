# Checking the opening results

The target is `OMA.S_wp_first_move_advantage_in_chess.main`. It asserts that both colours can avoid losing from the standard starting position under the registered rules. `Ergebnis.md` gives the results in German. The research archive contains the full source of all dependencies outside the pinned OMA statement and Mathlib.

Research by the GitHub account `ipt01titus`, using Codex with the session model identified as `GPT-6.2`. The December 6, 2026 investigation used the project rules and the previously checked opening data for the fixed e5 defence.

[Download the full research archive](./Schach-Eroeffnungswerte-und-neun-Zuege.zip)

## Lean

The project checkout uses Lean 4.33.1 and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Build the OMA chess statement in that checkout. Its source is in `reference/`. Extract the archive and run `python3 VerifyAll.py /absolute/path/to/formal-conjectures /absolute/path/to/empty-build-directory`. `lean-order.txt` gives the module order. The strict checks reject warnings and leave both implicit argument options disabled. `verification/Chess*.log` lists the axiom reports for the new modules. The failed full-target candidates are kept separately in `attempt/`.

| Module | Result |
| --- | --- |
| `ChessPawnScores`, `ChessPawnPairValues` | Connect White's score of zero, one or two half-points to the exact outcome. Prove 160 score inequalities with the actual prior positions and effective en-passant rights. |
| `ChessPawnFork` | A Black win in one of 64 specified openings forces White wins in two others. Those two classes of witnesses are disjoint across all 64 choices. |
| `ChessOpeningValueTable` | Minimax over the 400 actual continuation values is equivalent to the original target. The proof covers dead positions, prior history and the timing of draw claims. |
| `ChessTwentyMinimum`, `ChessReplyPolicies` | Twenty individual cells suffice for the given inequalities, and fewer cannot certify a draw in this abstraction. Characterise the sufficient first-reply policies when all twenty premises assert only that Black holds the selected cell. |
| `ChessPawnRepairs`, `ChessRepairSearch` | Give a full-target search that also permits exceptions to a fixed Black opening policy. |
| `ChessPawnLottery` | Prove a score bound against sixteen uniformly weighted pawn replies and a mixed-strategy theorem against a file selected independently. The random choice is confined to the specified opening experiment. |
| `ChessPawnHorizons`, `ChessFiniteFrontier`, `ChessNineFrontier` | Transfer bounded defences to the original game and reduce the two root survival bounds to 265 concrete board-only mate predicates. |
| `ChessPawnFEN` | Compare the 265 external inputs with the Lean table square by square, including the side to move, castling rights, en-passant field and halfmove clock. |

## Independent searches

`python3 Replay.py` checks the stored runs and policy coverage. `python3 Replay.py --mode search --jobs 4` rebuilds both programs, enumerates the openings and reproduces all search results. The seven-attacker-move check can take considerable time. In the last six FEN rows (indices 259–264), both implementations first consider captures of a queen, rook, bishop or knight when choosing a defence. This changes their move order. All other legal replies are still available. The workers share no mutable search state. Their only purpose is distributing independent starting positions. `python3 BindFens.py data/pending.fen fen-check.lean` reproduces the literal inputs used by `ChessPawnFEN`.

One search uses Disservin's legal-move implementation. The other uses Stockfish's legal moves and check detection. Each evaluates the alternating choice of an attacking move and all legal defending replies. Neither uses a positional evaluation. A reported distance of zero means the attacker has no forced checkmate up to the specified horizon. Draw claims can end play earlier. All hypothetical mating searches deliberately let play continue through such draws, so a negative result also excludes a forced mate under the official rules.

The finite checks are independent native computations. Lean checks the reduction, the complete opening policy and the correspondence of its inputs. The archive contains no Lean proof of an unconditional full-game outcome. Stockfish and its dependent audit program use the GPL. The Disservin header includes its MIT licence. Project material is under Apache 2.0.
