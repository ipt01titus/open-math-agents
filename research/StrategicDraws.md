# Strategic draws with twenty-four chess pieces

The original initial-position proposition remains open. This branch proves a strategy guaranteeing an exact draw from a family of middlegame positions with rooks, bishops, and all sixteen pawns. A checked 57-ply game reaches one such position from the official initial state.

The main declaration is [ChessControlledWallExamples.reachable_exact_draw](ChessControlledWallExamples.lean). It gives both colours an independent exact-draw strategy from the same live position, against every legal response by the other player. The position has 24 pieces. A second checked continuation from that position reaches mate, so the position is not dead.

## The strategy and its hypotheses

The pawn chains are White a4 b5 c4 d5 e4 f5 g4 h5, Black a5 b6 c5 d6 e5 f6 g5 h6. Kings stay in ranks 1–3 for White and ranks 7–8 for Black. White bishops occupy the shade of their pawn chain and Black bishops occupy the shade of theirs.

The defending player's rooks stay in the same deep region as its king. The opponent's rooks may move throughout the stepped area behind its own pawn chain, including the empty squares directly in front of it. Castling rights have expired and no en-passant square is present.

The defender uses the original f-bishop, alternating Bf1-e2 or Bf8-e7. Both squares remain empty or occupied by that bishop in alternation. Every legal opponent move leaves those squares and the defender's other pieces untouched. The opponent's pawns have no legal moves, even when its rooks offer sacrifices, because the defending pieces never enter the pawn capture squares. Rooks and the permitted bishops cannot cross their own chain. A king trying to cross meets an own pawn or an opposing pawn that guards its destination.

The proof covers every legal opponent response. The invariant also rules out check against either king, and the official draw and repetition rules ensure termination. It applies for arbitrary prior history and halfmove clock.

| Declaration | Verified result |
| --- | --- |
| [ChessBishopWall.dead](ChessBishopWall.lean) | The pawn barrier is dead with kings and any number of chain-coloured bishops in the deep regions. |
| [ChessBishopWallLine.from_initial](ChessBishopWallLine.lean) | A genuine game reaches such a 20-piece bishop wall after 69 plies. |
| [ChessRookCounter.counterexample](ChessRookCounter.lean) | A genuine game reaches the 24-piece example after 57 plies. A legal 14-ply continuation from it ends in mate. |
| [ChessControlledWall.opponent_next](ChessControlledWall.lean) | All opponent legal moves preserve the defending invariant. |
| [ChessControlledWall.toggle](ChessControlledWall.lean) | The bishop step is always legal, preserves the invariant, and swaps the two toggle squares. |
| [ChessControlledWall.draw](ChessControlledWall.lean) | A player following the toggle strategy guarantees an exact draw from this invariant. |
| [ChessControlledWallCheck.certify_sound](ChessControlledWallCheck.lean) | A finite board check certifies the invariant. |
| [ChessControlledWallExamples.reachable_exact_draw](ChessControlledWallExamples.lean) | Both players independently can force an exact draw from the live 24-piece example. |
| [ChessStrategicDrawSearch.exact_root](ChessStrategicDrawSearch.lean) | The executable search includes this strategic certificate, and its two full-depth answers are equivalent to the unchanged official initial-position target. |
| [ChessStrategicControls.accepts_all, rejects_black](ChessStrategicControls.lean) | The solver accepts the 24-piece example at every horizon and rejects Black in the existing forced queen-mate control. |

## The reachable position with 24 pieces

This game retains every pawn, all four original rooks, the two kings, and the original f1 and f8 bishops. Every move is checked in Lean against the merged statement, including the exact resulting board, castling rights, en passant, and repetition and halfmove rules. Every move is made in a live game.

```pgn
1. a3 a6 2. d3 Nh6 3. Bxh6 c6 4. h3 g6 5. Bg7 e6 6. Bf6 Qxf6 7. Nc3 Qxc3+ 8. Qd2 Qxd2+ 9.
Kxd2 h6 10. c3 b6 11. g3 f6 12. f3 d6 13. e3 c5 14. b3 g5 15. b4 Kd8 16. d4 a5 17. f4 Na6
18. e4 Kc7 19. h4 e5 20. Nh3 Bxh3 21. Rxh3 Rd8 22. d5 Kb8 23. b5 Nb4 24. f5 Nc2 25. Kxc2
Rd7 26. h5 Rc7 27. a4 Rch7 28. g4 Rb7 29. c4
```

The position has Black to move.

```text
1k3b1r/1r6/1p1p1p1p/pPpPpPpP/P1P1P1P1/7R/2K5/R4B2 b - - 0 29
```

Black can force a draw by alternating the bishop between f8 and e7. White independently can force a draw by alternating the bishop between f1 and e2. All the opponent's legal alternatives remain covered.

## Why freely allowing rook moves breaks the universal dead-position claim

In the same position, the following legal line ends in checkmate. Black offers a rook on a6. White takes it with the b-pawn, opens the barrier, advances the resulting passed pawn, and eventually promotes with mate. The existence of this line rules out a claim that every legal continuation of the rook wall is drawn.

```pgn
29... Ra7 30. Rh2 Ra6 31. bxa6 Ka8 32. a7 b5 33. Kc3 bxc4 34. Rb2 Bg7 35. Kxc4 Rb8 36.
axb8=Q#
```

[ChessRookCounter.terminal_mate](ChessRookCounter.lean) checks the mate. The strategic theorem covers an opponent who offers the same sacrifice while the defending player keeps following the bishop strategy.

## The 20-piece bishop wall

```pgn
1. b3 g6 2. g3 e6 3. Ba3 Qh4 4. Bb4 Qxb4 5. Nc3 Qxc3 6. Nf3 Qxa1 7. Qxa1 Nf6 8. Qxf6 c6 9.
Qxh8 a6 10. Qg7 d6 11. Qe5 f6 12. Qd5 e5 13. Qc5 Bh3 14. Qb5 Bg2 15. Ng5 Bxh1 16. Qc5 Bd5
17. Qxd5 h6 18. Qc5 Ra7 19. Qxa7 b6 20. Qxb8+ Kd7 21. Qc7+ Kxc7 22. h4 Kd7 23. Ne6 Kxe6
24. c4 g5 25. e4 a5 26. a3 c5 27. d4 Ke7 28. f4 Kd8 29. f5 Kd7 30. a4 Kd8 31. h5 Kc7 32.
d5 Kc8 33. g4 Kc7 34. b4 Kd8 35. b5 1/2-1/2
```

This retains all sixteen pawns and the original f-bishops. The trace additionally checks a mating alternative from the position immediately before the final pawn move. That proves no earlier dead-position ending was overlooked.

## The unresolved connection to the initial position

Neither player has been proved able to force entry into the strategic region from the normal starting position. A cooperative game reaches it, and each player has a full strategy once there. The missing step is a strategy producing a suitable pawn structure while removing or neutralizing the queens, knights and other-coloured bishops against arbitrary opponent moves.

The exact initial-position proof was attempted through ChessStrategicDrawSearch.exact_root. The official local checker reached the selected limit of 60,000 Lean heartbeats while evaluating the final Boolean goal. It returned no proof or refutation. No initial-position proof was submitted in this round.

## Reproduction

The dependency files from [the previous draw branch](https://github.com/ipt01titus/open-math-agents/tree/0a69b198d2499956deb8bde5434fac96f2c93b45/research) are unchanged. The merged statement blob is de1e1d32a3cd4c40385046577274dd07da4fc267.

A fresh build uses Lean 4.33.1 and disables implicit declaration inference. The axiom audits for the named results contain only propext, Classical.choice and Quot.sound. Run the following in the matching formal-conjectures checkout after preparing the merged OMAStatements.S_wp_first_move_advantage_in_chess module.

```sh
research_dir=/absolute/path/to/open-math-agents/research
export LEAN_PATH="$research_dir:$(lake env printenv LEAN_PATH)"
for module in ChessHistorySearch ChessBishopDraw ChessBishopRetro ChessPawnWall \
    ChessSealedPawns ChessSparseWalls ChessDrawSearch ChessBishopWall \
    ChessBishopWallTest ChessBishopWallLine ChessRookCounter ChessControlledWall \
    ChessControlledWallCheck ChessControlledWallExamples ChessStrategicDrawSearch ChessStrategicControls
do
    lean --root="$research_dir" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$research_dir/$module.olean" "$research_dir/$module.lean" || exit 1
done
```

The games and theorem names serve as regression cases for future strategies. The failed unrestricted-rook claim should be replaced at its point of use by the strategic invariant above.

[Official problem](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) · [Earlier safe-region reduction](https://github.com/lefttosolve2/open-math-agents/pull/192139)
