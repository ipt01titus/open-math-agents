# A forcing knight exchange before the queen preparation

The original initial-position proposition remains open. This branch proves an exact-draw strategy for a reachable 28-piece position containing all sixteen pawns, both queens and a knight on each side.

A checked game reaches the position after 116 plies. White can play Nxc7+, forcing ...Rxc7. The queen recapture is illegal because it exposes the diagonal pin. White then plays Qxb7+, and every legal recapture enters the previously verified 24-piece strategy.

The main declaration is [ChessKnightLine.reachable_exact_draw](ChessKnightReachable.lean). It gives White an unbounded strategy from that recorded history. A separate 28-piece composition has the corresponding strategy for Black. An initial-position trace to the Black composition has not been certified in this work.

## The forcing mechanism

Black Ka8 is boxed by Ba7, Qb7 and Rb8. White Qc6 pins Qb7 to the king. White Na6 can capture Black Nc7 with check. The king has no escape squares, a queen recapture would expose the diagonal check, and only Rc8 can remove the checking knight. Once ...Rxc7 is forced, White captures the pinned queen with Qxb7+. Black can recapture with the king or either rook. All three possibilities satisfy the old strategic invariant for White.

The strategy thereafter alternates Bf1-e2 and retains the defending rooks behind the pawn chain. The proof covers all legal opponent moves and draw claims, for arbitrary prior histories and halfmove clocks.

| Declaration | Verified result |
| --- | --- |
| [ChessKnightPreparation.white_draw](ChessKnightPreparation.lean) | Exact draw in a fixed 28-piece White composition, with a forced knight exchange followed by the queen preparation. |
| [ChessBlackKnightPreparation.black_draw](ChessBlackKnightPreparation.lean) | Exact draw in a separate Black composition after ...Nxc2+ Rxc2 Qxb2+ and any legal recapture. |
| [ChessKnightPreparation.queen_cannot_take_knight](ChessKnightPreparation.lean) | Qxc7 is illegal because Qb7 is pinned by Qc6 to Ka8. |
| [ChessKnightPreparation.old_policy_fails](ChessKnightPreparation.lean) | In the fixed example with White Kc3, Be2 Nxb5+ is legal and the prescribed Bf1 fails to answer the knight check. |
| [ChessKnightExchangeCheck.prepared_draw](ChessKnightExchangeCheck.lean) | An executable certificate composes a knight capture with all legal responses, each ending in the checked queen preparation. |
| [ChessKnightLine.actual_play, nondead](ChessKnightLine.lean) | All 116 plies from the official initial position are checked, and a three-ply mating continuation establishes that the final position is live. |
| [ChessKnightLine.reachable_exact_draw](ChessKnightReachable.lean) | White forces an exact draw from the reachable 28-piece history. |
| [ChessKnightLine.mate_preparation_rejected](ChessKnightReachable.lean) | After the recapturing rook moves away, Nxc7 is mate. The exact-draw preparation checker rejects that empty-reply branch. |
| [ChessKnightEndgameSearch.exact_root](ChessKnightEndgameSearch.lean) | The executable includes the knight certificate and retains its exact equivalence with the unchanged full initial-position target. |
| [ChessKnightControls](ChessKnightControls.lean) | Both fixed compositions are accepted at every horizon. The forced queen-mate negative control remains rejected. |
| [ChessReachableKnightControls.accepts_all](ChessReachableKnightControls.lean) | The actual 116-ply game history is accepted for White at every horizon, including the full rule-derived bound. |

## The game from the official initial position

The trace verifies legality, all resulting boards, turn, castling rights, en passant, halfmove clocks and repetition bounds. Before each move the game is live. The sample game uses cooperative play to reach the final position. The forcing strategy begins there.

```pgn
1. Nc3 a6 2. Nd5 Ra7 3. Nb4 a5 4. h3 e5 5. d4 b6 6. Bg5 Qxg5 7. e4 Qe7 8. a4 Nf6 9. c4 Nh5
10. d5 Nf4 11. Ne2 Ne6 12. Nf4 Kd8 13. Ng6 Na6 14. Nh4 Qxh4 15. g4 Qe7 16. f3 Rb7 17. f4
Ra7 18. f5 Ra8 19. h4 Ra7 20. h5 Rg8 21. Kd2 Rh8 22. Kd3 Ra8 23. Kc3 Ra7 24. Kb3 Rb7 25.
Ra3 Rg8 26. Kc3 Rh8 27. Rg1 Rg8 28. Rg3 c6 29. Kb3 Kc7 30. Rf3 Kb8 31. Rc3 Ka8 32. Qd4
Nac5+ 33. Qxc5 Rb8 34. Na6 Qd6 35. Qb5 Qc7 36. Qb4 Qb7 37. Qb5 Rh8 38. Qc5 Rg8 39. Qd6 g5
40. Qc5 Rg7 41. Qd6 Rg8 42. Qc7 Rh8 43. Qxc8 d6 44. Qd7 Rc8 45. Qe7 h6 46. Qd7 Be7 47. Qc7
Rhg8 48. Qd7 Bd8 49. Qe8 Bc7 50. Qd7 Bb8 51. Qc7 Ba7 52. Kc2 Rb8 53. Ra2 Rgc8 54. Raa3 c5
55. Qc6 Nc7 56. b4 f6 57. b5 Rd8 58. Ra2 Rdc8
```

The final position has 28 pieces and 16 pawns, with White to move.

```text
krr5/bqn5/NpQp1p1p/pPpPpPpP/P1P1P1P1/2R5/R1K5/5B2 w - - 3 59
```

The checked preparation is 59.Nxc7+ Rxc7 60.Qxb7+, followed by Kxb7, Rbxb7 or Rcxb7. The exact-draw guarantee then continues to the end of the game.

## Mating control and failed bishop-only policy

From the same final position, the alternative 59.Kb1 Rh8 60.Nxc7# is legal. Moving the c8-rook removes Black's only recapture of the knight. This supplies a direct test of the nonempty-reply condition in the tactical certificate.

In the fixed White composition, the king stands on c3. Starting the old bishop cycle instead of trading the knights permits Be2 Nxb5+. The next prescribed Bf1 is illegal. The two legal moves, the knight check and the illegal continuation are independently checked in Lean.

## Black's separate composition

White has Ka1, Qb2, Rb1, Rc1, Ba2 and Nc2. Black has Kc7, Qc3, Ra8, Rh7, Bf8 and Na3. Both retain the same full pawn chain. Black plays ...Nxc2+. The pinned white queen cannot recapture, and the only legal answer is Rxc2 from c1. Then ...Qxb2+ leaves exactly three recaptures, each entering the old Black drawing region.

ChessBlackKnightPreparation.black_draw covers all clocks and earlier histories for that position. The certified game above establishes reachability for the White example.

## What remains open

A strategy forcing entry into a suitable safe region from the normal initial position against arbitrary replies is still missing. The checked game establishes reachability of the 28-piece example.

The original goal was attempted through ChessKnightEndgameSearch.exact_root. The official local checker reached the selected limit of 60,000 Lean heartbeats while reducing the final Boolean evaluation. It returned no proof or refutation. No initial-position proof was submitted in this round.

## Reproduction

The dependency files from [the previous queen-exchange branch](https://github.com/ipt01titus/open-math-agents/tree/8510310414d118c497f53346c9c0624a4669dace/research) are unchanged. The merged statement blob is de1e1d32a3cd4c40385046577274dd07da4fc267.

A fresh build uses Lean 4.33.1 with automatic implicit declarations disabled. The axiom audits for the named results contain only propext, Classical.choice and Quot.sound. Run the following in the matching formal-conjectures checkout after preparing the merged OMAStatements.S_wp_first_move_advantage_in_chess module.

```sh
research_dir=/absolute/path/to/open-math-agents/research
export LEAN_PATH="$research_dir:$(lake env printenv LEAN_PATH)"
for module in ChessHistorySearch ChessBishopDraw ChessBishopRetro ChessPawnWall \
    ChessSealedPawns ChessSparseWalls ChessDrawSearch ChessControlledWall \
    ChessControlledWallCheck ChessStrategicDrawSearch ChessTacticalDraw ChessQueenExchangeCheck \
    ChessQueenEndgameSearch ChessKnightPreparation ChessBlackKnightPreparation ChessKnightExchangeCheck \
    ChessKnightEndgameSearch ChessKnightControls ChessKnightLine ChessKnightReachable \
    ChessReachableKnightControls
do
    lean --root="$research_dir" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$research_dir/$module.olean" "$research_dir/$module.lean" || exit 1
done
```

[Official problem](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) · [Earlier safe-region reduction](https://github.com/lefttosolve2/open-math-agents/pull/192139)
