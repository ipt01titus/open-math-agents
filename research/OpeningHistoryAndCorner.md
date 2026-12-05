# Sharing opening proofs and certifying an earlier historical draw

The Left to Solve conjecture asks whether each side can avoid defeat from the standard starting position. That question remains open. This branch proves when two opening histories can share a nonloss proof and establishes the value of 84 consecutive positions in a recorded master game. [Problem statement](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt) · [Earlier work](MasterOpeningPolicies.md)

## Two full moves from the starting position

| Quantity | Count |
|---|---:|
| Legal sequences of four half-moves | 197,281 |
| Distinct positions with castling rights, usable en passant, and side to move | 72,078 |
| Distinct positions with those features **and** the halfmove clock | 94,564 |
| Legal sequences of five half-moves | 4,865,609 |
| Five-half-move sequences outside the proved sufficient condition | 64 |

A strategy that forces checkmate can use a strictly decreasing rank on its continuation. If every relevant earlier position occurred at most once, that strategy can avoid creating a third occurrence, including a draw claim announced before making a move. Consequently the nonloss value for either colour agrees with the value at the same board and clock with an empty repetition history. Different clocks can confer different draw rights.

From a fresh start the four earlier boards before ply four are pairwise different by piece placement or side to move. The theorem therefore covers **every** four-ply opening. All 197,281 move orders need at most 94,564 distinct leaf evaluations per colour, a reduction of 52.1% at that depth. This comparison counts leaf values. The wall-clock saving for a complete solver remains unmeasured. At ply five, the sufficient test also applies unless the fourth move restored the initial piece placement and the fifth move preserved the clock. [History theorem](ChessSingleVisits.lean) · [Four- and five-ply proofs](ChessFourPlyMemory.lean)

Independent Python and C++ enumerations agree on the table. Both compare restored piece placements explicitly. On all 61,730 four-ply paths with a raw en-passant marking, the Python enumeration also tests the statement's definition using legal pawn moves. Exactly 258 paths have an effective en-passant right. The counts come from executable enumerations. Lean checks the history theorem used to interpret them. [Python enumeration](OpeningFourPlyCensus.py) · [C++ enumeration](OpeningFourPlyCensus.cpp) · [Results and sources](OpeningHistoryData.json)

## Choosing branches from master games

We queried 36 opening positions in the Lichess Masters explorer, with years 1952–2024. Of the 18 positions after `1.e4 X 2.Nc3 d5 3.exd5`, four had games in the database. Their counters total 1,051 games. In 1,048, Black played a pawn move or capture, resetting the clock. After `X = Nf6`, 1,016 of 1,022 games continued `3...Nxd5`. The counters include other move orders reaching the same position. Thirty-one distinct game records supplied candidates for closer analysis. [Explorer counts, game IDs and query URLs](OpeningHistoryData.json)

Lean verifies 149 distinct legal seven-ply move orders reaching the 47 Scandinavian endpoints in the previous policy. For each family, every outcome guarantee transfers to its representative. In a separate set of sidelines, proving nonloss for 231 specified representatives is equivalent to proving it for **all 372** legal replies. The expanded White policy has 306 sufficient obligations after sharing, down from 465 for the same expanded policy. It still requires a proof of each retained obligation. [Move orders](ChessMasterMoveOrders.lean) · [Sharing theorem and root reduction](ChessOpeningCompression.lean) · [Clock-aware search](ChessCompressedRoot.lean)

After `3...Nxd5`, White won 290 games, drew 409 and lost 317. The most frequent White continuation was `4.Bc4`, recorded 738 times in that query. Looking up the resulting position independently gives 742 games including other move orders. These contain six different Black moves, while Lean verifies 32 legal responses. For each of the 26 unobserved moves we examined every legal White capture and Black reply. Four admit a certified immediate material gain. After `4...Kd7`, `4...Bd7` or `4...Nd7`, White plays `5.Bxd5` and stays at least three material points ahead after every immediate Black reply. After `4...Ne3`, `5.fxe3` retains at least two. The scale assigns 1 to a pawn, 3 to a minor piece, 5 to a rook and 9 to a queen. Proving an eventual win or draw from any of these positions remains a separate obligation. [All 32 legal moves](ChessMasterBishopBranch.lean) · [Material certificates](ChessBishopMaterial.lean)

Two game records gave independently checked White wins. In Fries Nielsen–Livner (2012), 32.Qg6+ forces mate within five half-moves. White actually played 32.Rxg7+. In Varga–Donka (1995), 49.Ke5 forces mate within thirteen half-moves. White played 49.Ke4. Both certificates replay the recorded prefix from the standard initial state and cover every legal defence from the stated position. [Fries Nielsen proof](ChessMasterFriesResult.lean) · [Varga proof](ChessMasterVargaResult.lean)

## Tabatabaei–Shimanov, 2022

The earlier proof began after 73.Bxh4. Both sides can now force at least a draw **before 71.Bxh4**. White has king c6, bishop f2 and pawn a5. Black has king a8, knight h4 and pawns f3 and h5. Black's king can defend the promotion corner despite the remaining material. A separate certificate supplies White's strategy, covering 1,667 positions and 3,648 selected or compulsory moves. It handles cyclic play and all official draw rules. The two guarantees cover 84 consecutive recorded positions through 112.Bd4, with 79 distinct boards. Before 70...Nxh4, this work establishes Black's nonloss alone. [Historical prefix and result](ChessTabEarlierHistory.lean) · [Corner defence](ChessCornerReserve.lean) · [White strategy checker](ChessCyclicRows.lean) · [Game record](https://explorer.lichess.ovh/masters/pgn/946VLWNg)

## Verification and remaining work

The 35 new modules compiled with Lean 4.33.1. The dependency list includes 125 previously published modules. A separate bounded computation for each colour reached its 85,000-heartbeat kernel limit at the initial position. A complete answer still needs an unconditional strategy from the initial position for each colour. The high-frequency `...Nxd5` response is a concrete branch to work on, and each other legal response must remain covered. [Local audit](OpeningHistoryAudit.json) · [Standalone initial-position attempt](OpeningHistoryFullAttempt.lean.txt)

In the project's pinned formal-conjectures checkout, install the official chess statement as OMAStatements.S_wp_first_move_advantage_in_chess. Set RESEARCH to the absolute path of this branch's research directory, then run the following there. The Python census uses the chess module 1.11.2. The C++ census takes chess.hpp from Disservin/chess-library 0.9.12.

```sh
export LEAN_PATH="$RESEARCH${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r file; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R "$RESEARCH" -o "$RESEARCH/${file%.lean}.olean" "$RESEARCH/$file" || exit 1
done < "$RESEARCH/OpeningHistoryBuildOrder.txt"
python3 "$RESEARCH/OpeningFourPlyCensus.py"
c++ -O3 -std=c++17 -I"$CHESS_LIBRARY_INCLUDE" "$RESEARCH/OpeningFourPlyCensus.cpp" -o /tmp/opening-census
/tmp/opening-census
```
