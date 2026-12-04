# Certified draws in the formal chess game

The original problem asks whether each side can independently avoid defeat from the normal starting position. That question remains open. This branch proves exact game outcomes for specific classes of positions and checks which of them can be reached or avoided from the starting position. The Lean files import the merged chess statement, whose Git blob is de1e1d32a3cd4c40385046577274dd07da4fc267.

## Mathematical results

| Result | Lean declaration |
| --- | --- |
| With at most one king per side and all other pieces bishops confined to one square colour, a position with a safe last mover is dead. No continuation of any length can end in checkmate. | [ChessBishopDraw.dead](ChessBishopDraw.lean) |
| The player to move can force an exact draw by choosing a legal successor from which that player can force a draw. Opponent nodes require all legal responses. This remains sound for all clocks, earlier repetitions and optional draw claims. | [ChessBishopRetro.own_predecessor, opponent_predecessor, seek_sound](ChessBishopRetro.lean) |
| With White Kg1 Be4 and Black Kh3 Qf2 Bb5, White draws immediately with Kxf2. Kh1 Qh2# is a legal alternative. With White Ka5 Bc3 and Black Kc4 Ra6, Kxa6 is the only legal reply to check. The four-piece position is already dead. | [ChessBishopExamples](ChessBishopExamples.lean) |
| Sixteen pawns in a staggered barrier trap both kings behind their own ranks. In every continuation the pawns stay put and neither king can be checked. | [ChessPawnWall.sealed_next, dead](ChessPawnWall.lean) |
| White can exclude that particular barrier in at most five plies by 1.a4. After 1...a5 White plays 2.b4. All Black replies then permit bxa5 or have already removed a White pawn. Otherwise 2.a5 suffices. Black can independently exclude the wall in two plies by replying ...b5 to any of the twenty openings. Neither player has a strategy forcing this wall against every opponent response. | [ChessWallOpening.neither_can_force_wall](ChessWallOpening.lean), [permanent exclusion](ChessWallAvoidance.lean) |
| A general geometric criterion proves a dead position when a fixed set of blocked pawns confines the kings to disjoint regions. The criterion checks square occupancy, king adjacency, pawn attacks, blocked forward moves and guarded boundary squares. | [ChessSealedPawns.Correct, dead](ChessSealedPawns.lean) |
| Nine file patterns on three rank pairs give 27 further pawn layouts. Each occupied file has an opposing pair, no two occupied files adjoin, and every empty file adjoins an occupied file. The examples have six or eight pawns plus both kings, and allow arbitrary king locations inside the certified regions. | [ChessSparseWalls.correct, dead](ChessSparseWalls.lean) |
| In the live four-piece position before the last move of the bishop game below, White can force a draw immediately and Black independently can avoid defeat. | [ChessRootBridge.live_endgame_value](ChessRootBridge.lean) |
| The executable search can stop at certified bishop positions, at the staggered wall, or at any recognized sparse wall. With full fuel the two results are equivalent to the unchanged official proposition. | [ChessDrawSearch.certificate_sound, exact_root](ChessDrawSearch.lean) |

The material bound counts every ordinary capture, en passant and castling. No capture is possible in the first two plies. From the start, the 18-piece wall needs at least 16 plies, a 10-piece sparse wall needs at least 24, and an 8-piece sparse wall needs at least 26. [Opening lower bounds](ChessOpeningCaptureBounds.lean)

The 27 sparse layouts cover **14,400 distinct boards** before counting the side to move. For each of nine file patterns, the three choices of ranks admit 512, 576 and 512 pairs of king squares. Lean proves that different placements give different boards. Every placement is covered with either player to move and no en-passant square. Only the displayed game traces assert reachability from the start. [Counting and injectivity proofs](ChessWallCoverage.lean)

## Three games from the official initial position

Each trace checks the legal moves, the 64 squares after each move, castling rights, en passant, and repetition and halfmove rules. Before every move the game is still live. To exclude an earlier dead position, the traces include a separate legal continuation to checkmate from the position before the final drawing move. Both players cooperate along each listed line. The final result does not imply a forcing strategy along the whole line.

### Bishop endgame

White captures the final pawn on e4. The resulting position has a black bishop and the two kings. The length is 59 plies. [Checked trace](ChessBishopLine.lean)

```pgn
1. d4 Nh6 2. Bxh6 gxh6 3. Nc3 h5 4. Nb5 b6 5. Nxc7+ Qxc7 6. Qb1 Qxh2 7. Rxh2 Kd8 8. Rxh5
f5 9. Rxh7 Rxh7 10. e3 a5 11. Nh3 Rxh3 12. gxh3 a4 13. a3 d6 14. f4 d5 15. Qa2 Bb7 16.
Qxd5+ Bxd5 17. Bc4 Bxc4 18. b3 axb3 19. cxb3 Rxa3 20. Rxa3 Bxb3 21. Rxb3 Bh6 22. Rxb6 Bxf4
23. Rxb8+ Bxb8 24. Ke2 Bg3 25. h4 Bxh4 26. Kd3 Kd7 27. d5 e6 28. dxe6+ Kxe6 29. e4 fxe4+
30. Kxe4 1/2-1/2
```

### Staggered wall

Black closes the gap with ...c5. All sixteen pawns remain. The length is 90 plies. [Checked trace](ChessWallLine.lean)

```pgn
1. d4 Nh6 2. Bxh6 a6 3. b3 e6 4. Bg5 Qxg5 5. Na3 Bxa3 6. Qd2 Qxd2+ 7. Kxd2 Bc5 8. g3 c6 9.
f3 g6 10. a3 Bb4+ 11. c3 Bc5 12. e3 Bb4 13. Bb5 Bc5 14. h3 Bb4 15. f4 Bc5 16. b4 f6 17. h4
h6 18. Bd3 b6 19. Bb5 d6 20. Bc4 Ra7 21. Bd5 Re7 22. Be4 Bd7 23. Bf5 Rf7 24. Be4 Rhh7 25.
Bd5 e5 26. Bxf7+ Rxf7 27. Rh3 Bxh3 28. Nxh3 Rg7 29. Ng5 Rf7 30. Nxf7 Kxf7 31. e4 a5 32. h5
g5 33. g4 Kf8 34. b5 Bb4 35. a4 Bc5 36. Ra3 Bxa3 37. f5 Bb4 38. Kc2 Bc5 39. Kd3 Bb4 40.
Ke2 Na6 41. Kd3 Bc5 42. d5 Be3 43. Kxe3 Nb4 44. c4 Nd3 45. Kxd3 c5 1/2-1/2
```

### Sparse wall after the Scandinavian pawn exchange

The game starts 1.e4 d5 2.exd5, which permanently rules out the sixteen-pawn wall. Eight pawns survive on the a-, c-, f- and h-files and the game reaches a different certified draw. The length is 51 plies. [Checked trace](ChessSparseLine.lean)

```pgn
1. e4 d5 2. exd5 Qxd5 3. g4 Bxg4 4. Qxg4 Qxd2+ 5. Nxd2 g5 6. Qxg5 e5 7. Qxg8 Rxg8 8. Bg2
Rxg2 9. b4 Rxg1+ 10. Rxg1 Bxb4 11. Rg6 Bxd2+ 12. Bxd2 Na6 13. Rxa6 b6 14. Rxb6 f6 15. Rb8+
Rxb8 16. Bg5 Rb1+ 17. Rxb1 c6 18. Rb5 h5 19. Rxe5+ Kf7 20. Re8 Kxe8 21. f4 a6 22. c3 c5
23. h4 a5 24. a4 f5 25. Bd8 Kxd8 26. c4 1/2-1/2
```

## Verification

The clean build used Lean 4.33.1 with automatic implicit declarations disabled and an independent output directory. The printed axiom audits for the named results contain only propext, Classical.choice and Quot.sound. The project checker also tested a separate candidate for the exact initial-position theorem. Evaluating its full Boolean expression exceeded the local budget of 60,000 Lean heartbeats. No proof of the original proposition was submitted in this round.

To reproduce, build the merged module OMAStatements.S_wp_first_move_advantage_in_chess in the project's matching formal-conjectures checkout. Set LEAN_PATH to the research directory followed by the checkout's lake environment. Compile the listed modules in order from that checkout. Each file imports the previous modules it requires.

```sh
research_dir=/absolute/path/to/open-math-agents/research
export LEAN_PATH="$research_dir:$(lake env printenv LEAN_PATH)"
for module in ChessHistorySearch ChessBishopDraw ChessBishopRetro ChessBishopExamples \
    ChessPawnWall ChessPawnBarrierLimits ChessWallAvoidance ChessWallOpening \
    ChessSealedPawns ChessSparseWalls ChessDrawSearch ChessBishopLine \
    ChessWallLine ChessSparseLine ChessRootBridge ChessCaptureBounds \
    ChessOpeningCaptureBounds ChessWallCoverage 
do
    lean --root="$research_dir" -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -o "$research_dir/$module.olean" "$research_dir/$module.lean" || exit 1
done
```

[Official problem](https://lefttosolve.com/p/wp-first-move-advantage-in-chess) · [Earlier safe-region reduction](https://github.com/lefttosolve2/open-math-agents/pull/192139)
