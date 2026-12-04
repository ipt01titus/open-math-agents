# Drawing while retaining all friendly pieces

The original initial-position chess-draw conjecture remains open. This branch removes an unnecessary friendly-material restriction from the controlled pawn-wall strategy. The defender can retain a queen, both knights, both bishops and both rooks. Only the safe bishop moves, alternating Bf1-e2 or Bf8-e7. All other friendly pieces stay deep behind the barrier.

Two separate legal games from the official initial position reach the enlarged region. The White example takes 47 plies and the Black example takes 49 plies. Each endpoint has 28 pieces. The defending side retains all 16 of its initial pieces throughout its game. From its respective endpoint that side can force an exact draw against every legal continuation, with no bound on the subsequent strategy.

These are cooperative routes to the region. A matching negative theorem proves that neither player can force even this fixed pawn chain from the initial position. The enlarged family therefore cannot by itself complete an opening strategy.

## Invariant and proof

The pawn chain is unchanged: White a4 b5 c4 d5 e4 f5 g4 h5, Black a5 b6 c5 d6 e5 f6 g5 h6. Enemy pieces may be kings, rooks and chain-coloured bishops in the earlier controlled region. Friendly non-pawns may additionally have any kind, provided they stand in the deep home region (ranks 1-3 for White, ranks 7-8 for Black). The safe bishop must have exactly one of its two toggle squares occupied and the other empty. There are no en passant or castling rights.

The new geometry proves that every diagonal from one deep home region to the other crosses a fixed pawn. A knight cannot jump between those regions. Together with the old rook barrier, these facts prove neither king is checked, even with arbitrary friendly queens, knights and other-coloured bishops present. Every opponent legal move preserves the region and leaves the defender's deep squares untouched. The bishop toggle remains legal. The existing finite-game theorem then yields an unbounded strategy.

The new certificate contains the old controlled region. It does not admit arbitrary opponent queens or knights. The earlier knight-check counterexample remains relevant: ignoring an opponent knight while toggling the bishop is unsound.

| Declaration | Verified result |
| --- | --- |
| [ChessReservedWall.no_check](ChessReservedWall.lean) | Both kings are safe throughout the enlarged region. |
| [ChessReservedWall.opponent_next](ChessReservedWall.lean) | Every opponent legal move preserves the invariant and all defender deep squares. |
| [ChessReservedWall.toggle](ChessReservedWall.lean) | A legal bishop toggle preserves the region. |
| [ChessReservedWall.draw](ChessReservedWall.lean) | The defender forces exact draw for arbitrary earlier histories and halfmove clocks. |
| [ChessReservedWallCheck.certify_sound, old_region](ChessReservedWallCheck.lean) | A sound executable certificate, and inclusion of the old region. |
| [ChessReservedExamples.white_draw, black_draw](ChessReservedExamples.lean) | Separate compositions retain all 16 friendly pieces, including their eight original home-rank pieces. |
| [ChessReserveLine.actual_play, no_friendly_losses](ChessReserveLine.lean) | The 47-ply White example has a live legal game history with no White material lost at any prefix. |
| [ChessBlackReserveLine.actual_play, no_friendly_losses](ChessBlackReserveLine.lean) | The 49-ply Black example has a live legal game history with no Black material lost at any prefix. |
| [ChessReservedReachable.white_reachable, black_reachable](ChessReservedReachable.lean) | Each respective history has 28 pieces, 16 friendly pieces and an exact-draw strategy, and is not Dead. |
| [ChessReservedEndgameSearch.exact_root](ChessReservedEndgameSearch.lean) | Search with the additional certificate remains equivalent to the unchanged full initial-position target. |
| [ChessReservedControls.actual_white, actual_black](ChessReservedControls.lean) | Both actual histories are accepted at every horizon, including the full rule-derived bound. |
| [ChessReservedControls.old_white_uncertified, old_black_uncertified](ChessReservedControls.lean) | The earlier combined certificate did not recognize the new compositions. The old forced-mate negative control remains rejected. |
| [ChessReservedObstruction.neither_can_force_chain, neither_can_force_reserved](ChessReservedObstruction.lean) | Neither player can force this fixed pawn chain or the new region from initial, regardless of extra material. |

## White retains all 16 pieces

The target is reached after 47 plies, with Black to move. All eight White non-pawns are back on their original home-rank squares. White's only captures remove Black's queen, both knights and the other-coloured bishop.

```pgn
1. e4 e5 2. Qh5 Nh6 3. Qxh6 d6 4. Qh5 Qh4 5. Qxh4 Be7 6. a4 Kf8 7. Qg5 Bd8 8. Ke2 Nc6 9. Ke1 Ne7 10.
Qxe7+ Kg8 11. Qh4 Bh3 12. Qxh3 Kf8 13. Qf3 Ke8 14. d4 a5 15. d5 b6 16. Qd1 c5 17. b4 f6 18. b5 g5
19. c4 h6 20. f4 Be7 21. f5 Bf8 22. g4 Ra7 23. h4 Ra8 24. h5
```

```text
r3kb1r/8/1p1p1p1p/pPpPpPpP/P1P1P1P1/8/8/RNBQKBNR b - - 0 24
```

The endpoint admits this alternative 14-ply mating continuation:

```pgn
24... Kd8 25. Qd2 Kc8 26. Qxa5 Rb8 27. Qc3 Be7 28. Qd2 Rd8 29. Qa5 Bf8 30. Qa8 Be7 31. Qc6#
```

It proves the endpoint is not a dead position. White can choose the safe bishop policy instead of that cooperative mating line and force exact draw.

## Black retains all 16 pieces

This is a different checked game and a different endpoint, reached after 49 plies with Black to move. All eight Black non-pawns are back on their original home-rank squares. Every Black piece survives at every prefix. The White bishop finishes on d1, a permitted chain-coloured deep square.

```pgn
1. a3 e5 2. e4 Qh4 3. Nh3 Qxh3 4. d3 Qh4 5. Qh5 Qxh5 6. Be2 a5 7. Kf1 Qg4 8. Bd1 Ke7 9. Nc3 Ke8 10.
Ne2 Qxe2+ 11. Kg1 Qh5 12. Bh6 Qxh6 13. Kf1 Qf6 14. Ke1 Qd8 15. a4 d6 16. b4 b6 17. b5 c5 18. c4 f6
19. d4 g5 20. d5 h6 21. f4 Ra7 22. f5 Ra8 23. g4 Rh7 24. h4 Rh8 25. h5
```

```text
rnbqkbnr/8/1p1p1p1p/pPpPpPpP/P1P1P1P1/8/8/R2BK2R b - - 0 25
```

The endpoint admits this alternative 15-ply mating continuation:

```pgn
25... Be6 26. Be2 Bxd5 27. Kd1 Bxe4 28. Kc1 Qd7 29. Rb1 Qxb5 30. Rd1 Qxa4 31. Bf1 Qa2 32. Be2 Qc2#
```

Both traces check every move, every resulting board, side to move, castling rights, en passant, halfmove clocks and repetition bounds. Before each recorded move no forced ending has occurred. The mating continuations supply live-position witnesses for all prefixes.

## A proved obstruction at the opening

The initial position fails the new certificate. More strongly, ChessReservedObstruction.neither_can_force_chain and neither_can_force_reserved prove that neither player can force entry into any board containing this fixed pawn chain, even with arbitrary extra pieces. The board-only condition is weaker than the complete new certificate, so this also rules out forcing the enlarged strategy region.

Black prevents White from forcing the chain by playing ...b5 after each of the 20 legal first moves. The eligible Black pawn budget drops below eight permanently. White prevents Black from forcing it by playing a4 and then a5 unless ...a5, in which case b4 followed by bxa5, or an earlier pawn loss, suffices. The obstruction is permanent after at most five plies. Every intermediate prefix is separately checked not to contain the target chain. This guard matters: leaving a target later would not exclude reaching it earlier.

The proof uses the earlier eligible-pawn monotonicity theorem but strengthens the old obstruction from the 18-piece sealed wall to every board containing the required pawns. A full initial-position solution needs additional target regions or another strategy that handles different pawn structures and pawn losses. This does not refute either initial-position non-loss claim.

The official local check of the unchanged original target, using ChessReservedEndgameSearch.exact_root, exhausted the selected limit of 60,000 Lean heartbeats during the final Boolean evaluation. This gives no proof or refutation. The failed candidate was archived locally and removed from proofs/. No original-position proof was submitted in this round.

## Reproduction

All seventeen older dependencies match [parent commit 28fd47a215a9c5cfcd7047f82516eebac6dafd6e](https://github.com/ipt01titus/open-math-agents/tree/28fd47a215a9c5cfcd7047f82516eebac6dafd6e/research). The merged statement blob is de1e1d32a3cd4c40385046577274dd07da4fc267.

The 26-module clean rebuild uses Lean 4.33.1 with automatic implicit declarations disabled. Named result audits contain only propext, Classical.choice and Quot.sound. Run the following in the matching formal-conjectures checkout after preparing the merged OMAStatements.S_wp_first_move_advantage_in_chess module.

```sh
research_dir=/absolute/path/to/open-math-agents/research
export LEAN_PATH="$research_dir:$(lake env printenv LEAN_PATH)"
for module in ChessHistorySearch ChessBishopDraw ChessBishopRetro ChessPawnWall \
    ChessSealedPawns ChessSparseWalls ChessDrawSearch ChessControlledWall \
    ChessControlledWallCheck ChessStrategicDrawSearch ChessTacticalDraw ChessQueenExchangeCheck \
    ChessQueenEndgameSearch ChessKnightExchangeCheck ChessKnightEndgameSearch ChessPawnBarrierLimits \
    ChessWallAvoidance ChessReservedWall ChessReservedWallCheck ChessReservedExamples \
    ChessReservedEndgameSearch ChessReserveLine ChessBlackReserveLine ChessReservedReachable \
    ChessReservedControls ChessReservedObstruction
do
    lean --root="$research_dir" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$research_dir/$module.olean" "$research_dir/$module.lean" || exit 1
done
```

[Official problem](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) · [Earlier conditional safe-region reduction](https://github.com/lefttosolve2/open-math-agents/pull/192139)
