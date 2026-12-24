# Four further entries following a first White noncapture

The common setup is ...Nc6, ...d6, ...Be6, ...Nf6, ...Qd7. The local checker reaches the identical board by commuting the last two moves. The common path itself is checked by search/late.cpp. If White has not entered ranks 5–8, repeat ...Ra8–c8 and ...Rc8–a8. The verifier checks the five setup moves and the shuttle entirely inside Black's half. Its coordinates reflect the ranks, so a8 has index 0 and h5 index 31.

Suppose White first enters on White's sixth move or later by a noncapture. Black survives through the fifth entry in both phases for 53 certified pairs of piece type and destination. This includes every arrival that does not attack f7, plus all arrivals on g6. Bh5, Qh5, Ne5, Ng5 and Nh6 remain open in this calculation. [EXTRA.md](EXTRA.md) adds two cases in the a8 phase. No inference about White's ability to force mate follows from a missing certificate. The 58 candidates are geometric possibilities. The enumeration makes no reachability or frequency claim.

## Optional attackers

An optional attacker is an extra White piece whose presence on a specified square need not be tracked. The verifier allows it to appear and disappear. For the main group, the source masks permit White pawns anywhere on rank 5, rooks on rank 5 or a6, b6, g6, h6, bishops and queens on b5 through g5, and a knight on h5. In particular these masks cover any single first arrival of the listed types. Additional groups use one optional knight or queen.

1. For a Black move, every optional source square is a possible blocker. No Black quiet move may land on one. A capture of a tracked attacker may use the target because the optional piece cannot simultaneously be there.
2. For White attacks and arrivals, optional blockers are omitted. Each optional source contributes the attacks appropriate to its type, subject only to the definite blockers. Removing uncertain blockers only increases the White possibilities. An optional queen belongs to both slider masks. The arrival enumerator may also grant a queen when just a rook or bishop was allowed.
3. When an optional attacker moves to the core, its arrival is handled as a new entry. Any destination of a rank-5 White pawn lies on rank 6, which is already included by the exterior knight test. Every other optional source is checked explicitly by `approach`. If an optional attacker vanishes from the core, its absence is already covered. A quiet outside move does not change any definite occupancy.
4. The masks are fixed during recursion. The live cache is cleared when they change. The standard local proof then applies to the enlarged set of possible attackers. Each checked Black reply ends in a position certified for four further entries. A reversible quiet shuttle between positions that both cover all entries permits arbitrarily many exterior moves.

The verifier gives direct Black replies for the remaining certified cases. A double step ...g5 occurs only immediately after the first White entry by a nonpawn. No White pawn can be on the adjacent files on rank 5 at that time, so White has no en passant capture.

After ...hxg6, the verifier handles the open h-file by examining each possible next target. Where the ordinary four-entry check is insufficient, it tests each arriving type explicitly, permits a Black reply that keeps the attacker under observation, and requires a strategy for the remaining three entries. Both endpoints of the a8–c8 shuttle pass this test.

## Replay

```sh
g++ -std=c++20 -O3 -march=native rankproof.cpp -o rankproof
./rankproof
```

All displayed moves use real board coordinates. The two reply columns refer respectively to Black's rook on a8 and c8.

