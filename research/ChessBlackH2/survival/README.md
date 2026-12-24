# Finite lower bound for Black in R2.H2

**Result.** In ordinary chess from the initial position Black has a strategy
avoiding checkmate through White's tenth move, including a possible mating
move at ply 19. All 20 legal first moves passed the search. If White can
force checkmate, the earliest possible worst-case bound is at least move
11 (ply 21). Shorter mates against cooperative or mistaken play are possible.

This is a computer-assisted bound. It depends on the correctness of the
C++ implementation, its correspondence to chess, and the argument below.
It does not settle the outcome of perfect play. No correspondence theorem
connecting this program to the Lean definitions has been formalized.

## Relation to R2.H2

The bounded region in H2 checks the current position when its index is
positive, and index zero is unrestricted. A search through the first
`m` White moves therefore gives the variant with `S (2*m+1) initial`.
To see this, take the positive regions to contain the histories along the
strategy tree at the corresponding remaining index, use empty regions at
higher indices and all histories at zero. At ply `2*m−1`, Black, if in a
live position, still has a legal reply since the position is neither mate
nor stalemate. At ply `2*m` White is to move, so the Black-mate test is
automatic and every move reaches region zero. At any earlier ended position
one can stop. Draw claims can be ignored throughout.

For this run the index is **21**. R2.H2 asks for **11801**. This calculation
neither proves nor refutes H2. It also bounds the number of plies, regardless
of the number of captures or pawn moves.

## Reproduction

The search uses GNU C++17 and threads. The recorded build used g++ 14.2.0
on x86-64 Linux. Run these commands from this directory.

```bash
bash reproduce.sh ten
bash reproduce.sh quick
python3 counts.py
# The separate Python comparison requires chess==1.11.2.
bash reproduce.sh audit
```

The full search uses six workers and a shared table of 2^24 entries
(about 1.25 GiB plus thread-local caches). For other hardware use
`g++ -std=c++17 -O3 -march=native -pthread actual.cpp -o actual` and
`./actual 10 22 2` for two workers with a smaller table. Each successful
run ends with `verified 20 / 20`. Only the number of successful openings
and the boolean result must agree across runs. Cache replacement, thread
scheduling and timings change the counters.

- `counts.py` checks the recorded logs for the complete first-move list,
  worker counts and consistency of cache statistics. Its totals include
  repeated positions and explored defenses that failed. It does not replay
  the search.
- `ten.log` records depth 10. The root lines give the Unix time, worker,
  normalized first move, pass bit, cumulative depth-one calls and local
  cache size. The worker rows give the remaining depth, calls, calls
  after cache lookup, nodes using a proof for outside moves, nodes using
  a complete local proof and failed defense attempts.
- `plain.log` records depth 7 with both the local proof and the last-move
  check filter disabled. `nine.log` records ordinary depth 9.
- `audit.log` records a deterministic comparison against the Python
  chess package 1.11.2 (Python 3.12.16). The reference uses its own legal
  moves and a direct recursive minimax, with no board-region reduction.
  It compared 5,592 test evaluations and 174,640 legal moves, including
  388 promotions, 124 castles and 38 en passant moves. The sample contains
  5,454 one-move, 120 two-move and 18 three-move evaluations. The C++ side
  was also run under the undefined-behavior sanitizer. Sample comparisons
  can expose bugs but cannot establish full correspondence.

## Full-board recursion

`rules.hpp` is the board and move generator from the beginning of
`ChessReset118/census/split.cpp`. Exchange piece colors and reverse the
ranks. This bijection preserves the legal moves, including pawn direction,
castling sides and en passant. The program's side 1, moving first from
rank eight, is real White. Side 0 is real Black. For example, the log's
`e7e5` is White's `e2e4`.

At a node `attack(p,d)` every legal attacking move must survive, with
`d` counting the current and remaining attacking turns. A move survives
if `defend(q,d−1)` succeeds. This requires some legal reply reaching
`attack` at that reduced depth, or stalemate. If no attacking move is
legal the universal condition is vacuous. At depth zero the only loss
is immediate checkmate of the defender. We omit draw claims and automatic
draw endings, which can only make successful defense harder. The board,
piece colors, castling rights and en passant target suffice for this
stronger test. A cache hit requires full equality and a previously verified
depth at least as large. Only successes are stored. No position is merged
on the strength of its hash alone.

The defender tries captures in its first three ranks, then the moves
Nc6, d6, Be6, Qc8, Nf6 and a rook shuttle in actual Black coordinates,
then other captures and all legal moves. These are ordering preferences.
The special moves in the list are ordinary nonpromoting quiet moves. Only
Be6 has an intermediate square (d7). Their source piece, empty destination,
intermediate square and own king's safety are checked. Other moves use
the general move generator.

At the last attacking turn only checks matter. The filter keeps every
promotion, possible en passant move and king move (including castling).
A remaining move can check by landing on an attacking square or by
uncovering a slider. A slider's direct check extending past its own old
square would require that square to have been the first blocker on a
ray containing a compatible enemy slider, possibly that same piece.
This case is included in the discovered-check filter. All retained candidates
are applied and checked for legality, check and evasion.

## Local sufficient condition in local.hpp

All coordinates in this section use the normalized board. The core is
a subset of ranks 1–4 containing all defender pieces. Except for explicitly
recorded intruders, every enemy piece is outside. The initial local call
uses the first four ranks minus attacker-occupied squares, with no en
passant target and no attackers on ranks 1–2. The core can shrink later.
Outside occupancy and enemy material are arbitrary. A positive local
answer must hold for every legal realization.

`safe` requires the king's knight-neighbor squares and all queen rays
up to and including the first known blocker to lie in the core. It also
checks all recorded hostile pieces directly. Every pawn and enemy king
attack is covered by the adjacent ray squares. Thus external pieces
cannot check, even if they are rearranged outside. A local defender
move is confined to the core, treats its holes as blockers and uses no
castling, double pawn move or en passant. Any selected move is followed
by another safety check. In particular no local defender move grants
the attacker en passant rights.

Induct on the positive number of attacking turns remaining.

1. An outside move staying outside changes no core square. Enemy castling
   is confined to rank eight. An enemy pawn double step ends on rank five.
   En passant by the attacker has been excluded. For more than one turn,
   a single legal waiting move in the core with a positive recursive
   answer suffices for all outside moves. On the last turn safety alone
   suffices. The full-board function `pass` uses just this case and still
   enumerates every move entering the core.
2. An entry from outside changes only the landing square inside, removing
   its previous defender if present. The possible landing squares are
   covered by reverse queen rays and knight jumps. They include adjacent
   king and pawn moves. For each landing, `entry` may exhibit an immediate
   recapture with a positive recursive answer. If the entering piece
   were a king, the guarded landing itself would have been illegal.
   Otherwise the defender may discard this square from the core and
   exhibit a quiet reply with a positive recursive answer on the smaller
   core. This treats the intruder as completely unconstrained outside.
3. With two turns remaining there is also the option to keep the actual
   intruder type and exhibit a quiet reply leading to a positive last-turn
   test. The reply may depend on the type. The function `inbound` covers
   the possible types by reverse move geometry with all external blockers
   removed. It includes all four promotion types. A king cannot enter a
   square already attacked by a known defender, even a pinned one.
4. On the last attacking turn `one` checks new entries as above, now
   using explicit types. If an earlier intruder was retained, it can also
   move within the core, including pawn promotions, or leave the core.
   For departure the code requires safety after removing it. Recorded
   intruders are never on the attacking pawn starting rank. For each
   resulting internal position `lives` proves absence of check or exhibits
   a safe capture or quiet evasion. This is precisely what suffices to
   exclude mate on the final attacking move.

The sufficient condition is deliberately conservative. Whenever a local
proof fails, the search falls back to actual moves, except for any subset
already justified by the outside-move case. No evaluation score, time
cutoff or assumption that the five-move formation can always be reached
enters the result.
