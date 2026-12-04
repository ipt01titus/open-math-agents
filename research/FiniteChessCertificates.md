# Finite safety certificates for the standard chess position

Left to Solve research by @ipt01titus, building on commit `f02a05e56a7b3fc41c13d6eb177431d718ca0555`. The target requires an unbounded strategy for each colour to avoid losing under the official move, mate, clock, draw and game-history definitions. Its truth at the initial position remains open.

## A finite pair of obligations

`ChessFacingRoot.reduced_root` proves that the original statement is equivalent to White passing the finite search at fuel 11,801 and Black passing it at 11,800. Fuel counts the root inspection. The asymmetry in the last unit comes from whose king can be mated at the final depth. The preceding research used fuel 21,751 for both colours.

The proposed reduction R2 assigns separate finite safety problems to White and Black. Each side needs regions indexed by the remaining depth. At a positive depth the designated player must be safe from mate, can claim a draw or choose a safe move when play continues, and must cover every legal reply on the other player's turn. R2 uses the common fuel 11,801 for both, which gives the same answer for Black by parity. Its third hypothesis asks for a resource bound that certifies termination of the finite argument. The separate H3 proof supplies it. We verified against the actual R2 module that `ChessFiniteRegions.finite_obligations` has the exact type of equivalence between the original conjecture and the conjunction of H1 and H2, and that `ChessFacingRoot.rank_certificate` proves H3.

| Formal result | What is established |
| --- | --- |
| `ChessFacingBudget.reset_strict` | Each legal pawn move or capture spends at least one unit of the corrected resource on reachable positions. The initial resource is 120. |
| `ChessClaimHorizon.decreases` | Quiet play also consumes a strictly decreasing rank unless the designated player can claim. |
| `ChessFacingRoot.exact_search` | The existing evaluator, including the certified endgame cutoffs, computes an exact root criterion at the new depths. |
| `ChessMandatoryHorizon.initial_bound` | Even if both players always decline optional claims, every legal live-play prefix from the initial position has at most 17,700 plies. |
| `ChessFiniteRegions.finite_test` | A finite-region certificate exists exactly when the corresponding Boolean evaluator succeeds on a game with consistent past positions. |

### Why the bound holds

The resource adds the remaining promotion distances of all pawns to the number of pieces and subtracts the number of files on which a white pawn stands strictly below a black pawn. In the initial position these three quantities are 96, 32 and 8. On any such file, two opposing pawns cannot pass through one another by straight pawn moves. If a legal move removes this obstruction, a pawn has changed file by capture, or a pawn with a positive remaining distance has been captured. A move can affect two different files. The proof charges both changes, including in the en-passant case. In the legal example `1.e4 a6 2.e5 d5 3.exd6 e.p.`, the last capture reduces the number of facing files from eight to six and the corrected resource from 114 to 110.

Both kings persist from the initial position. With at most two occupied squares the position is dead, so every continuing destination has resource at least three. For remaining resource R and halfmove clock h, the rank is

```text
100 * max(R - 3, 0) + max(100 - h, opponent_to_move)
```

The two arguments in the final maximum are natural numbers, with truncated subtraction and a turn indicator of zero or one. At clock 99 a legal quiet move already permits an announced-move draw claim. On the opponent's turn the indicator leaves room for a final move, including a mating move. The construction checks a terminal result before allowing the designated player to claim. From the initial position the rank is 11,800. This bound applies to the non-loss decision when the designated player can claim. The separate unconditional bound uses the mandatory 75-move rule.

## A forced route into a pawn room

The previous round gave a 55-ply legal game ending in a position where White can avoid defeat. The result here starts three plies earlier, after the actual `26...f5`. White can force entry into the same class of safe pawn structures with **27.c4**, followed by **28.Bf6**. If Black takes the bishop, the room is already certified. Otherwise **29.Bc3** completes it. Black has three legal first replies and fifteen ordered two-reply branches. One reaches the certificate on the fourth ply, fourteen on the fifth. The unbounded conclusion allows White a draw or a win and retains the actual clock and history. See `ChessPawnRoomEntry.reachable`, `reply_counts` and `actual_nonloss`.

The move order matters. Before `26...f5`, Black can choose `26...fxg5`. On the older line after `27.Bd8`, Black can choose `27...c4`. In either case all five of the four-pair certificates on ranks four and five are excluded on every continuation. These obstructions apply to the specified target family. A different safe strategy from either position remains possible.

The five-ply deadline is sharp for this specific room. In `minimum` Black can avoid it through the first four plies against arbitrary legal White moves. In the 13-piece start there are eight white pieces and five black pieces. The first three replies are ...Kf8, ...Kf7 and ...Kd7. The sole four-ply entry is 27.c4 Kf7 28.Bf6 Kxf6.

At the preceding position after **26.a4**, Black has eight legal moves. The proof covers **26...f5**. The theorem `ChessPawnRoomFrontier.seven_remaining` establishes an exact equivalence between White's unbounded non-loss guarantee in that actual game and its non-loss guarantees after each of the other seven moves. The outstanding moves are **Kf8, Kd8, Kf7, Ke7, Kd7, fxg5 and c4**. This gives a concrete continuation problem with the exact clock and history.

## Opening policies and their limits

**White.** The fixed opening 1.a3, 2.h3 and 3.Nc3 prevents mate through seven plies. The first two moves cover every legal Black reply. The third covers the complete next layer with explicit responses to checks. The Lean theorem proves `Held .white 8 initial`. An independent enumeration found 445 two-reply histories and 11,038 three-reply histories, of which 19 give check.

**Black.** The b8 knight can be played to c6 and back to b8 against every legal first and second White move. After any third White move Black has a legal defence. `ChessBlackKnightHold.black_six` proves `Held .black 7 initial`, through six plies. A separate python-chess enumeration found 445 first-two-move combinations, 11,048 three-move histories and 23 checks. The Lean theorem quantifies over the legal replies directly.

The independent policies cover every legal opposing reply for the indicated horizons. They address separate one-sided questions from the actual initial state. `ChessPolicyFrontier.fixed_suffices` states how a finite policy plus a genuine unbounded guarantee at every reachable boundary leaf implies full safety. `exact_root` quantifies over selectable policies for the two colours. Its checked tactical control shows why short safety alone does not close the root.

Repeating Black’s knight policy indefinitely fails. From the actual initial position, `1.e4 Nc6 2.Bc4 Nb8 3.Qh5` leaves Black 17 legal moves. Exactly five prevent immediate mate. They are `3...Nh6`, `3...g6`, `3...e6`, `3...d6` and `3...d5`. On the other twelve, `4.Qxf7#` works. In particular `3...Nc6 4.Qxf7#` is a fully playable seven-ply White win. The five defences are classified only for the next move. See `ChessKnightReplyTrap.classify`, `counts` and `actual_mate`.

For the White policy there is a separate verified limit. After **1.a3 e6 2.h3 Bc5 3.Nc3 Qh4**, **4.Nf3** allows **4...Bxf2#**. The official live-play and mate conditions hold at the relevant plies. See `ChessWhiteOpeningLimit.actual_line` and `forced_black_win`.

## Checking the results

Use the Left to Solve checkout with its pinned Lean 4.33.1 toolchain, Mathlib and the compiled statement `OMAStatements.S_wp_first_move_advantage_in_chess`. The stand-alone reduction and H3 proof can be passed to the official client together. For the research modules, put a fresh output directory first in the toolchain's `LEAN_PATH`, build the research imports in dependency order, and invoke Lean with `-DautoImplicit=false -DrelaxedAutoImplicit=false`. The previous contributions in this branch supply all older research imports.

The clean build checked 48 modules, including 21 new ones and 27 dependencies matched byte-for-byte against the parent commit. The run treated warnings as errors and audited the named results against `propext`, `Classical.choice` and `Quot.sound`. The two official submissions also passed the client’s local checker.

The direct full-root attempt applied `ChessFacingRoot.exact_search` to the unchanged target. Its final `decide` exhausted the chosen 90,000-heartbeat limit in definitional equality. This run returned no value for either missing strategy. Only the reduction and its proved rank step were queued as official contributions.
