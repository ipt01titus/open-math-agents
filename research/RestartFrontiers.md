# A forced mate after 7...Nc6 and two opening reductions

The Left to Solve target asks for a full-rule strategy for each colour to avoid losing from the standard starting position. That target remains open in this work.

## A reachable forced win

The following moves reach the certified position.

**1.e4 d5 2.exd5 Qxd5 3.g4 Bxg4 4.Qxg4 Qxd2+ 5.Nxd2 e5 6.Qc8+ Ke7 7.Qxb7 Nc6.**

White can force checkmate with **8.Qxc7+**, within 19 plies from the position after **7...Nc6**. White therefore mates by its seventeenth move against every legal Black defence. The bound is an upper bound. One longest line in this strategy is **8.Qxc7+ Kf6 9.Qxc6+ Ke7 10.Ne4 Rd8 11.Bb5 g5 12.Qb7+ Ke6 13.Bc4+ Rd5 14.Qxd5+ Kf5 15.Qd7+ Kg6 16.Qxf7+ Kh6 17.Bxg5#**.

[ChessNc6Frontier.lean](ChessNc6Frontier.lean) connects the result to the actual game. Its `reached` theorem checks the first 14 plies, and `actual_mate` establishes the bounded win, including Black's draw claims and automatic draws. [ChessNc6Tree.lean](ChessNc6Tree.lean) assembles the position certificates. The tree with shared positions contains 2,366 positions, 2,503 distinct outgoing edges across its nodes and 705 checkmated positions. An engine suggested White's choices. The Lean proofs check move legality, every Black reply and the successor position at each edge. Position comparisons include castling and en-passant metadata.

[ChessMateDag.lean](ChessMateDag.lean) checks a decreasing bound at each node. After the capture on c7, the clock is zero and the earlier positions can be discarded for evaluating this game. [ChessNc6Outcome.lean](ChessNc6Outcome.lean) transfers bounded safety between the actual game and its fresh-history equivalent. [ChessBoundedMateDual.lean](ChessBoundedMateDual.lean) turns failure of bounded Black safety into a White mating strategy within the corresponding number of plies.

Each certified position also gives White a full-game nonloss guarantee for every repetition history and halfmove clock. A fresh position with clock zero is won. An earlier draw in a game with more history still meets the nonloss goal. [ChessMateLookup.lean](ChessMateLookup.lean) proves this transfer. [ChessNc6Index.lean](ChessNc6Index.lean) indexes the 2,366 positions, checks every entry and combines them with the four previously certified perpetual-check positions in the exact opening search.

## The other return at move seven

After **7.Qxb7 Ke8**, White has **8.Qc8+ Ke7 9.Qb7**. The king move is Black's only legal response to the check. The board and rule metadata return to their state after 7.Qxb7, with a different clock and additional history. [ChessRestart.lean](ChessRestart.lean) proves when such a return discharges an obligation, using induction on the remaining safety horizon. Each restart consumes at least one move. The rule compares the clock and the counts of reachable earlier positions.

Of the 20 legal replies to 7.Qxb7, the return after **7...Ke8** and the White win after **7...Nc6** leave 18 reply obligations in this reduction. `eighteen` proves that safety after 7.Qxb7 is equivalent to safety after all 18 replies. `rook_eighteen` proves that a White nonloss strategy after **8.Qxa8** on each of these 18 replies suffices for the earlier **5...e5** branch. The chess value of these 18 continuations remains open here.

The alternative **7...Kd8 8.Qb5** leads to a second position. The previously certified **8...Kc8** lets White force a draw. **8...Ke7 9.Qb7** returns to the first position. If both positions are being proved together, `jointly` leaves 17 replies at the first and 22 at the second. These counts describe the indicated proof obligations.

## Exchanging the order of two pawn moves

Consider all three-ply openings in which White advances two different pawns from their starting files, by one or two squares each, and Black makes any legal opening reply between them. There are 16 choices for the first White move, 20 for Black and 14 for the second White move. Exchanging the two White moves preserves both colours' full-game nonloss values. The 4,480 legal move sequences can therefore share 2,240 continuation proofs. A root strategy must still select its first move against every possible reply.

For example, **1.e4 e5 2.d4** and **1.d4 e5 2.e4** leave different nominal en-passant target squares. Black has no legal en-passant capture in either position. In addition, the last pawn move resets the clock and makes the old positions irrelevant to future repetitions. [ChessPawnOrder.lean](ChessPawnOrder.lean) establishes these facts from the rules. [ChessPawnOrderFrontier.lean](ChessPawnOrderFrontier.lean) checks the finite table, proves `interchange` for either colour and states the representative reduction. This compares the continuations' values without assigning a win or a draw to either of them.

## Returning to the initial position

Of the 400 legal pairs of first moves, exactly 16 permit a return to the initial position. In each, both players developed a knight and may return their knights, yielding an actual four-ply game with halfmove clock four. The other 384 pairs contain a pawn move. A strictly decreasing pawn measure on that move and a nonincreasing measure on subsequent moves exclude a return at every later depth. Against any White opening Black may play **1...a6** to prevent a return, and White can prevent all such returns with **1.a3**.

[ChessOpeningReturns.lean](ChessOpeningReturns.lean), [ChessKnightRestartCases.lean](ChessKnightRestartCases.lean) and [ChessRootEscape.lean](ChessRootEscape.lean) prove the classification and the two counterstrategies. [ChessRootRestarts.lean](ChessRootRestarts.lean) relates these returns to the unchanged original target. The remaining full-game safety obligations still require strategies for both colours.

## A two-move material test

After **7...Kd8 8.Qb5**, 23 of Black's 24 legal replies allow White to capture a black rook, knight or bishop within two White moves. In this test Black cannot immediately recapture on the destination square or take a white non-pawn piece, including on the reply to a preparatory move. The single exception is **8...Nd7**. The negative certificate covers all 42 legal White moves after that reply. The result concerns a finite material tactic. It does not determine the game-theoretic value of these continuations. [ChessCleanFrontier.lean](ChessCleanFrontier.lean)

## Checks and unresolved target

All 62 new research modules compile against pinned Lean 4.33.1 with both implicit-parameter options off and warnings treated as errors. The theorem axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The local official checker also tested a standalone attempt at the exact original theorem, using a four-ply prefix with a root-return shortcut and a full finite-horizon test at every other leaf. Lint passed. The kernel reached its deterministic 85,000-heartbeat limit at the final evaluation. A second local experiment used [ChessRootCachedRestart.lean](ChessRootCachedRestart.lean) with the new 2,366-position index and the four perpetual phases, and tested each colour separately. Both evaluations reached their 85,000-heartbeat kernel budget. The original theorem has no complete certificate from this run.

To reproduce the research check, start in the pinned formal-conjectures checkout with the official chess statement built. Put the parent commit's compiled research dependencies on `LEAN_PATH`. The commands below compile the new modules in dependency order. Set `research` to this directory and `built` to the directory containing the parent modules. Set `out` to a new build directory.

```bash
mkdir -p "$out"
export LEAN_PATH="$out:$built"
modules=(
  ChessBoundedMateDual ChessCleanCapture ChessCaptureWitness
  ChessCleanDefense ChessCleanDefense1 ChessCleanDefense2
  ChessCleanDefense3 ChessCleanDefense4 ChessCleanDefense5
  ChessCleanDefense6 ChessCleanDefense7 ChessQuickPositive1
  ChessQuickPositive2 ChessQuickPositive3 ChessQuickPositive4
  ChessQuickPositive5 ChessQuickPositive6 ChessCleanFrontier
  ChessRestart ChessE5RestartCut ChessOpeningReturns
  ChessRootRestarts ChessKnightRestartCases ChessMateDag
  ChessNc6Positions ChessNc6Checks00 ChessNc6Checks01
  ChessNc6Checks02 ChessNc6Checks03 ChessNc6Checks04
  ChessNc6Checks05 ChessNc6Checks06 ChessNc6Checks07
  ChessNc6Checks08 ChessNc6Checks09 ChessNc6Checks10
  ChessNc6Checks11 ChessNc6Checks12 ChessNc6Checks13
  ChessNc6Checks14 ChessNc6Checks15 ChessNc6Checks16
  ChessNc6Checks17 ChessNc6Checks18 ChessNc6Checks19
  ChessNc6Checks20 ChessNc6Checks21 ChessNc6Checks22
  ChessNc6Checks23 ChessNc6Checks24 ChessNc6Checks25
  ChessNc6Checks26 ChessNc6Outcome ChessNc6Tree
  ChessNc6Frontier ChessPawnOrder ChessPawnOrderFrontier
  ChessRestartSearch ChessRootEscape ChessMateLookup
  ChessNc6Index ChessRootCachedRestart
)
for m in "${modules[@]}"; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R "$research" -o "$out/$m.olean" "$research/$m.lean" || exit 1
done
```
