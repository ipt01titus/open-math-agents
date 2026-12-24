# The first ten resets in ordinary chess

This is a finite computational test, independent of Lean. A reset is a pawn move or capture, counted once if both. En passant and promotions are reset moves. Castling is quiet.

The test asks whether the defender can avoid being mated up to and including the tenth reset, choosing only reset moves on its own turns. The attacker may make any legal move. Both sides start with all castling rights, the standard arrangement, White to move.

## Result

Both searches succeeded. White's search made 21,535,118 attacker and 177,169,792 defender calls. Black's 20 individual searches made 538,939,754 attacker and 4,077,926,332 defender calls in total, excluding the initial split. Every legal first move appeared exactly once. See `white10.log` and `black10.log`.

## Verification method

The remaining number of resets is initially 10. On a defending turn, try legal reset moves in deterministic order until a successful choice is found. If none works, accept only stalemate. On an attacking turn require success against *every* legal move, so a position where the attacker cannot move succeeds. Each reset spends one unit. At zero remaining, reject precisely when the defender was just mated. Automatic and claimed draws are ignored, as any extra draw can only help the nonloss test. Any nonterminal search branch consumes at least one unit per pair of plies, so no search with this policy exceeds 20 plies. This is a strategy search, not an assertion that the first legal pawn move always works.

The optional memoization table stores successful attacker positions. A matching entry must agree exactly on piece types and colours, en passant square, and castling flags. The attacker colour is constant within a table. A success with at least as many remaining resets implies success here by truncation. A collision with a different board replaces an entry and cannot be used as evidence. Counts include trial moves discarded by backtracking and are not counts of distinct positions. The `lastChecks` counter is the number of final attacking reset moves tested for mate, including those that do not give check.

## Reproduction

Run `bash reproduce.sh` with g++ supporting C++17 and Python 3 with chess 1.11.2. The script runs perft at depths one through five, compares all legal moves, reset flags and check status in 29,955 generated positions against python-chess, and independently tests the first five reset horizons with python-chess. It then searches for White from the root and for Black separately from each legal White first move. `check_slicing.py` rejects any missing, duplicated or unsuccessful first move. Set `JOBS=1` for serial evaluation. The program uses about 160 MiB per process. For an uncached small test use `NO_TT=1 ./split 1 6`. In the logs, the number following the colour is 1 on success. A zero would only indicate failure of the restricted policy.

The result does not specify the game value after the tenth reset. It does not cover every line of a single game tree played with an arbitrary defence, nor establish a global draw strategy. An attacker that can force a win must admit a defence that delays mate until after this many resets. The mate itself may be a quiet move. The count is unrelated to the 50-move limit, which bounds consecutive non-reset plies.
