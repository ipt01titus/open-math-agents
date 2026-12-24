# A lower bound on histories in a White winning strategy

Any strategy forcing a White win from the initial position must have at least **22,710 leaves** when unfolded through ten plies, retaining early mates as leaves. This is a finite C++ calculation conditional on move generation. It gives a necessary condition on a counterexample to R2.H2. It establishes neither the game value nor any lower bound on the size of a compressed proof. Many paths may reach the same position.

## The relaxed problem

Start at the initial position. At each White turn choose one legal move. At each Black turn include a separate child for every legal reply. Stop after the chosen horizon, or sooner if there is no legal move. Count each stopped history once. Permit even losing White choices. Ignore clocks, repetition, dead positions and draw claims.

This relaxation contains every White winning strategy, even one whose decisions depend on history. In a winning tree, every earlier terminal under the official rules must be checkmate with Black to move. A stalemate, automatic draw, White claim, or available Black claim at a live node would preclude that win. Checkmate takes precedence over automatic draws. Thus forgetting those other stopping rules cannot extend a branch of a genuine winning strategy. A White mate in one terminates its branch with one leaf. Including moves that lose or draw can only lower the minimum.

Let L(p,h) be the minimum leaf count from position p with h plies left. Induction on h gives this recurrence.

* If h is zero or p has no legal move, L(p,h) is 1.
* On White's turn, take the minimum of L(q,h−1) over legal moves p to q.
* On Black's turn, sum L(q,h−1) over all legal moves p to q.

Different histories reaching the same position can choose independently. The suffix minimum depends only on the current position and the remaining horizon, so cached values preserve the count. Extending the horizon can only increase the minimum or leave it unchanged. Truncating any longer strategy replaces each continuation by one leaf.

| Plies from the initial position | Minimum in the relaxation |
|---:|---:|
| 2 | 20 |
| 4 | 314 |
| 6 | 719 |
| 8 | 4,250 |
| 10 | 22,710 |

All five minima are attained in the relaxation after 1.e4. At ten plies, every other opening has at least 22,711 leaves. This optimization concerns the number of histories only. It gives no recommendation about optimal openings for winning chess.

## What Lean checks

`Prefix.lean` imports the official chess statement only. It enumerates moves by both squares and all possible promotion fields, then filters with the official `Legal` predicate. `WhitePrefix.cost` is the unbounded recurrence above. `WhitePrefix.Tree` counts finite prefixes with legal White moves, every legal Black reply, and the official game histories. Its terminal rule requires checkmate with Black to move.

* `WhitePrefix.from_win` derives such a prefix at every horizon from a White win guarantee. The proof excludes drawn endings and claimable Black draws.
* `WhitePrefix.lower` proves that every such prefix has at least the stated local lower bound.
* `WhitePrefix.necessary` combines these results for the recurrence with all legal moves. With `BlackH2.exact_counterexample.mp`, a refutation of H2 supplies the required White win guarantee.
* `WhitePrefix.nondecreasing` shows that adding one ply cannot lower the recurrence.

Run `lean Prefix.lean` with the official statement compiled and its directory and Mathlib on `LEAN_PATH`. The axiom report is in `prefix.log`. The numerical calculation and the agreement of the C++ move generator with the official predicate remain outside Lean.

## Reproduction

Run `bash verify.sh` with GNU g++ supporting C++17. It takes the existing move generator from `../../ChessReset118/census/split.cpp` up to the perft function. Set `CENSUS` to its absolute path for a different directory layout. The script runs three jobs by default, using about 170 MiB per process. Set `JOBS=1` for serial evaluation. The census directory documents checks of that move generator.

Each row of `results.log` gives one legal first move in UCI notation and the five counts at even horizons, each capped at 22,711. The smallest value in each column is below the cap, so each column minimum is exact. The script generates all first moves, evaluates every row and compares the sorted output with the log. When the bound is reached at an earlier depth the same bound follows at all greater depths by truncation.

For the last horizon the program can initialize each opening with its exact eight-ply count if it falls below the cap. It replaces that count one Black reply at a time. For each reply it subtracts its exact eight-ply contribution and adds its ten-ply contribution up to the remaining cap. The eight-ply count is an admissible reserve by truncation. Once the running total reaches the cap the remaining replies need no extension.

A recursive call with positive cap C returns min(C, L). At White nodes the current best becomes the new cap. At Black nodes, if n legal replies are found, reserve one leaf per reply. If n reaches C there is no need to continue. Otherwise let S be the running total, initially n. For each reply replace its reserved unit by the child count capped at C−S+1. Stop when S reaches C. All stored costs stay in the interval from 1 to C. A cached lower bound may answer a query only when at least as large as its cap. Every cache hit compares the full board, castling rights, en passant square and depth. Only White nodes are cached.

For a separate check, `python3 crosscheck.py` with chess 1.11.2 uses a different move generator and plain recursion. It checks the first three horizons with a cap of 720 and no transposition table. It also tests mate in one, mate for either side, and stalemate, then compares each count against the C++ log. Its output should equal `check.log`.
