# What master games establish about the Scandinavian Defence

The Left to Solve starting-position conjecture remains open. This branch proves a full-rule draw from a historical position, a reusable four-corner endgame theorem, and forced wins for both colours in other games. It also checks a policy against all 47 legal replies to 3.Nc3. The starting-position target asks for a non-losing strategy for each colour.

## A draw 39 moves before the players stopped

Tabatabaei–Shimanov, Chess.com Rapid Chess Championship 2022, reached the following position after 73.Bxh4. Black has only the king on a8. White has the king on c6, bishop on h4 and pawn on a5. The bishop cannot guard a8, the pawn's promotion square. The recorded game ended after 112.Bd4. Both colours can guarantee nonloss already at move 73. The proof covers every legal deviation and includes the official repetition, claim and automatic termination rules. [Game record](https://explorer.lichess.ovh/masters/pgn/946VLWNg) · [Historical position and theorem](ChessMasterTabResult.lean)

Black keeps its king within one square of the promotion corner. When the king is away from the corner, it can return there. It can capture a newly promoted piece on that square because the attacking king, wrong-coloured bishops and rook pawns cannot protect it. When the defending king is on the corner, each legal king move stays in that small area. If there are no moves, the position is stalemate. The other side is safe against a bare king. The proof generalizes the classical wrong-bishop rook-pawn endgame to both files, both colours, additional same-coloured bishops and multiple pawns on the same rook file under the stated board and rule conditions. [Full theorem](ChessMasterRookPawn.lean) · [Executable recognizer](ChessMasterCornerCache.lean)

The recognizer also handles all four orientations, a rook pawn still on its starting square and the en-passant field after a double push. [Checked cases](ChessMasterCornerCases.lean)

It passes on all 79 recorded positions from ply 145 through ply 223, comprising 74 distinct board positions with turn and move rights. One successful check settles both nonloss questions. As a scale comparison, enumerating all legal move sequences from the first position gives 4,074 at depth five, 61,399 at depth six and 3,607,413 at depth eight (ordinary perft, without draw adjudication). These are move sequence counts. No end-to-end speedup factor from the standard starting position was measured.

## Two proven attacks

| Game | Position and first move | Verified conclusion |
|---|---|---|
| Nakamura–Firouzja, 2020 | After 15...Kxe6, White starts with 16.Nxf6+ | White can force checkmate within 15 plies, at most eight White moves. The certificate uses 84 positions and covers every legal Black reply. [Game](https://explorer.lichess.ovh/masters/pgn/nU54GU85) · [Proof](ChessMasterNakaResult.lean) |
| Chigaev–Grischuk, 2019 | After 31.Rdg1, Black plays 31...bxc2+ | Black can force checkmate within seven plies, at most four Black moves. The recorded game ends before checkmate. [Game](https://explorer.lichess.ovh/masters/pgn/3IMB0kze) · [Proof](ChessMasterGrischukResult.lean) |

Both horizons are upper bounds. The kernel checks the move trees and the actual histories from the initial position. Stockfish supplied candidate moves. Its evaluations are outside the proofs.

## A white loss and the missing history in an endgame lookup

Praggnanandhaa–Wei Yi, London 2024, is recorded as 0–1. Under the formal rules, White could secure a draw on four turns. Before playing on move 105 White could announce Qd4. At moves 106 and 108 White could announce Qd3+. Before White's 109th move the current position had itself appeared three times, at plies 204, 208 and 216. The kernel checks the game through ply 216 and the four draw strategies independently of any tablebase. The PGN does not document a submitted claim. [Game](https://explorer.lichess.ovh/masters/pgn/35NnJaDI) · [Legal history](ChessMasterWeiGame.lean) · [Draw claims](ChessMasterWeiClaim.lean)

At move 109 the seven-piece Syzygy lookup lists just two winning moves for White, Qd4 and Qc3. Either move leaves Black an immediate threefold claim in the actual game. Lean proves that White cannot force a win after either one. White actually played Qd8. Syzygy classifies that successor as drawn. [Raw lookup](https://tablebase.lichess.ovh/standard?fen=1b6/1P3pk1/5r2/8/6K1/3Q4/8/8%20w%20-%20-%2039%20109) · [Saved move-by-move response](MasterOpeningData.json) · [Proof](ChessMasterHistoryTrap.lean)

Of the 29 legal moves, the tablebase gives Black a win after eight and a draw after nineteen. In the eight winning evaluations, separate Lean proofs establish the needed lower bound for Black by a short route to a bare opposing king or a favourable terminal position. Black covers every White reply. Together with the two verified repetitions this leaves just the nineteen draw evaluations as premises for a formal two-sided draw at move 109. Those nineteen values are external tablebase evidence, and the Lean theorem keeps all nineteen assumptions explicit. [Reduction and eight certificates](ChessMasterWeiRemaining.lean)

In the recorded draw Giri–Artemiev, 2021, Black could announce 42...Rd2 and claim repetition. Once that move was played, White had an immediate claim. [Game](https://explorer.lichess.ovh/masters/pgn/x8FQMDWk) · [Proof](ChessMasterGiriClaim.lean)

## Master games as a move-ordering guide

The Lichess Masters explorer, with both years inclusive from 1952 through 2024, contains 15,056 games reaching 1.e4 d5 2.exd5 Qxd5 3.Nc3. White won 5,681, drew 5,794 and lost 3,581. White scored 56.97% with draws counting half. These are observational results from the selected database and position. [Explorer](https://explorer.lichess.ovh/masters?play=e2e4,d7d5,e4d5,d8d5,b1c3&since=1952&until=2024&moves=40&topGames=15) · [Aggregate data](MasterOpeningData.json)

| Black's third move | Games |
|---|---:|
| Qa5 | 7,756 |
| Qd6 | 5,716 |
| Qd8 | 1,459 |
| Qe5+ | 113 |
| Qe6+ | 11 |
| Qg5 | 1 |

We took the explorer's top games at the common position and after each of those six replies, up to 15 per query, then removed duplicate game IDs. All 75 resulting PGNs replayed legally and reached the common position at ply five. The sample contains 27 White wins, 27 draws and 21 Black wins. Its selection favours games ranked highly by the explorer. [75 game IDs and annotations](MasterGames.csv) · [Explorer implementation](https://github.com/lichess-org/lila-openingexplorer)

Lean gives a complete partition of the 47 legal replies after 3.Nc3. In 36 cases White can take the queen immediately. In 32 cases Black cannot immediately recapture the capturing piece. Of the eleven responses which avoid immediate queen capture, five were absent from the sample of 15,056 games: Qc5, Qc6, Qd4, Qd7 and Qf5. The chosen policy handles checks with Be2 and the occupied d4 square with Nf3 after Qd4. It usually chooses d4 against a retreating queen. Each of its 47 proposed White actions is legal. The tactical classifications establish no general nonloss guarantee for those positions. [Classification](ChessMasterOpening.lean) · [Policy and proof](ChessMasterOpeningPolicy.lean)

For White, 93 specified continuation obligations suffice for the starting position under this policy. They comprise 19 alternatives to 1...d5, 27 alternatives to 2...Qxd5, and the 47 full-rule games after the selected fourth White move. Each obligation still asks about a complete game against any defence. A separate Stockfish probe examined all 47 chosen continuations at 140,000 nodes per position and the five highest White scores at 1.2 million nodes each. The engine reported no forced mate at those budgets. Of the 47 selected continuations, 43 can discard the entire earlier history. Each of the remaining four needs three earlier positions. The equivalence holds for either player and every outcome predicate. [History compression](ChessMasterOpeningHistory.lean)

The two sides of the original target have separate proof obligations. [Formal root cut](ChessMasterOpeningPolicy.lean)

## Verification and reproduction

The study uses Lean 4.33.1 with the project's pinned formal-conjectures statement. The completed lemmas use only propext, Classical.choice and Quot.sound, or a subset. The tagged draw guarantees are expressed in the exact game's rules. The two-sided fortress result has precisely the two nonloss guarantees of the platform goal with the historical game state in place of the standard initial state.

The official single-file attempt uses 90 opening-book entries, a seven-ply guided prefix and the exact search with the four-corner rule. At opponent nodes it checks every legal continuation. Unknown positions fall back to the full evaluator. The official local checker passes lint and reaches its 85,000-heartbeat kernel limit at the final theorem. Neither starting-position half has been established. [Standalone attempt](ChessMasterOfficialAttempt.lean.txt) · [Official local verdict](MasterOpeningRootCheck.json)

The cumulative lookup also retains the previous 2,366-position Scandinavian mate index and its perpetual-check entries and adds 84 White tactical entries and 15 Black entries from the two historical wins. Running the cumulative seven-ply policy search separately for each colour again reached 85,000 kernel heartbeats for each. Entries derived from a win with empty history are used as nonloss certificates with more history, because extra draw rights matter. [Combined lookup](ChessMasterIndex.lean) · [Earlier work](RestartFrontiers.md)

To reproduce the new Lean modules, first build the earlier research dependencies into the Lean search path as described in the linked earlier work. Run the new modules in [dependency order](MasterOpeningBuildOrder.txt) from a pinned, initialized formal-conjectures checkout. For each module use the following command after setting RESEARCH to the absolute path of this research directory.

```sh
export LEAN_PATH="$RESEARCH${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r file; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R "$RESEARCH" -o "$RESEARCH/${file%.lean}.olean" "$RESEARCH/$file" || exit 1
done < "$RESEARCH/MasterOpeningBuildOrder.txt"
```
