# Two forced losses in Tal–Kristiansen, Reykjavík 1986

The historical game ended in a draw after 30.Qe6+. Two unplayed alternatives lose by force. After **30.Qc8+ Rxc8**, Black mates within nine Black moves counting 30...Rxc8. After **30.Qf8+ Rxf8**, Black mates within ten Black moves counting 30...Rxf8. These are upper bounds. The strategic value of the standard initial position remains open.

The starting position for both counterfactuals is the actual game after 29...Kg8. Its FEN is `r5k1/pb2p1b1/6N1/3n1Qp1/1p1q4/6N1/P1P2RPP/6K1 w - - 8 30`. The PGN supplies its preceding history. In the previous contribution the nonloss obligations had been reduced from 34 legal White moves to 32. The two forced losses reduce that list to 30. The 30 moves can still include further losses, draws or a winning attempt.

| Certificate | Positions | Legal strategy edges | Bound |
| --- | ---: | ---: | --- |
| From 30.Qc8+, with 30...Rxc8 selected | 32,901 | 35,296 | 17 half-moves |
| From 30.Qf8+ Rxf8 31.Nxf8 | 28,949 | 31,752 | 17 half-moves |
| Other White replies after 30.Qf8+ Rxf8 | 19 replies | Separate finite trees | At most 7 further half-moves after each reply |

For example, 30.Qf8+ Rxf8 31.Kf1 permits 31...Qxf2#. The longest certified line after 30.Qf8+ starts with 31.Nxf8. The verifier checks every legal White reply throughout each graph. At Black nodes it verifies one legal continuation. A nonnegative rank decreases along every edge, and every terminal node is checkmate with White to move.

The graph after 31.Nxf8 starts with the half-move clock at zero after a capture. In the c8 graph the first Black move captures the White queen. Positions with the former material cannot recur. During each subsequent strategy path ranks decrease even after identifying boards that differ only by a legally unusable en-passant field. This rules out a third occurrence including an announced White move. All paths are shorter than the clock thresholds, and every nonterminal node has a continuation to mate. The small-tree checker separately replays the original history and checks the draw rights at each node.

## Move selection and coverage

One Black response was selected for each of the 32 previously unresolved White moves. Stockfish suggested candidates. Its scores and principal variations do not enter any certificate. After these Black responses there are 445 legal White replies counted with the preceding moves. Sixty-five have explicit small mate trees. Ten end within one further half-move, seven within three, twenty-five within five and twenty-three within seven. The two large graphs overlap 24 of those trees and settle 16 additional replies. The remaining 30 first moves have 364 White replies still to account for after removing certified losses.

In four of those 364 replies Black can restore the starting board in one move. The four-ply returns are Qf7+ Kh7 Qf5 Kg8, Kh1 Qf6 Kg1 Qd4, Ne4 Nf4 Ng3 Nd5 and Nf1 Qf6 Ng3 Qd4. The restored position has the old history as a sublist and a larger clock. A strategy may restart there using the existing history-dominance theorem. This leaves 360 continuations for the selected defensive policy.

## Reproduction

The PGN is taken from the PGN Mentor collection of Tal games. Install `python-chess==1.999` and `chess==1.11.2`, then run `python3 VerifyTalTactics.py` in the directory containing the PGN and the certificate JSON. The verifier replays each legal move, includes all White alternatives, checks end states and rank descent, and computes the coverage counts. The engine is unnecessary for verification.

`python3 ExportTalRows.py rows` produces the identical two inputs used for a second check implemented with the project's official Lean chess rules. With the research modules compiled using Lean 4.33.1 and the pinned project dependencies, run the following commands with the compiled research directory on `LEAN_PATH`.

```sh
lake env lean --run RunTalRankedRows.lean rows/F8-rows.txt 0 28949
lake env lean --run RunTalRankedRows.lean rows/C8-rows.txt 0 32901
```

Both complete runs succeeded. In each, `rowOK` is the Lean predicate whose soundness is proved by `ChessRankedTactics.sound`. These executable checks are distinct from a kernel theorem evaluating every entry of a closed table. `ChessRankedTactics.freshWin` proves that a bounded forcing tree of depth below 100 yields a win with fresh history and zero clock.

The standalone attempt `TacticalOpeningAttempt.lean.txt` checks the original target using the exact full-horizon evaluator with a verified tactical shortcut. The official local checker reached the final kernel computation and reported a deterministic timeout with the bound set at 85,000 heartbeats. No proof PR is justified by these local wins.


## Combined acceptance audit

The independent OlimpBase file for the 12th Reykjavik Open (round 1, board 3) reproduces the same 59 half-moves and the draw recorded in the supplied PGN. The last move actually played was 30.Qe6+. Tournament archive: https://www.olimpbase.org/ind-nordic/reykjavik-1986.html

The strict Lean theorem `ChessTalGraphEvidence.localResult` proves that acceptance of the two ranked graphs, their concrete roots and the 65 short historical trees implies both Tal losses and the exact reduction to 30 White first moves. The complete acceptance predicate evaluated to true using the exported tables and the original game history. The calculation checked entry 6096 of the c8 graph against the board after 30...Rxc8. The Python verifier independently checked all the legal replies, terminal boards and draw conditions.

The kernel also checked separate unconditional victory theorems for **45 of the 65** short trees. It directly reduced **11,392 of the 28,949** f8 graph rows before the research checkpoint. The full executable table runs covered all rows of both graphs. A closed kernel proof evaluating the entire pair of tables remains outstanding.

`ChessTalAuditedResult.remainingReplies` connects the four returns and the winning branches to the 360 remaining defensive obligations. `ChessRankedCache.certified` proves that a lookup hit from a valid ranked table supplies nonloss at any matching board, including histories other than the recorded game. A second initial-position attempt used the complete f8 table behind a validity check. Its final full-horizon computation also timed out at 85,000 heartbeats.

For the combined Lean replay, export the two text tables, make the research modules available on `LEAN_PATH`, copy `ReplayTalFullEvidence.lean.txt` to a temporary file ending in `.lean`, and run Lean on that file with `TAL_F8_FILE` and `TAL_C8_FILE` set to the absolute paths of the exported tables. The direct checker for the 65 short trees can also be run with `lake env lean --run RunTalShortTrees.lean`. `GenerateTalKernelRows.py F8 output` and `GenerateTalKernelRows.py C8 output` generate the individual kernel blocks for independent replay.

Two further White moves, 30.Qe5 and 30.Qf4, received an engine mate-in-eleven score. Their strategy graphs exceeded the exploratory budget. They remain among the 30 open first moves.
