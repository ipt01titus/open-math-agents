# Black's defence in moves and landings

[FOUR.md](FOUR.md) extends the four-landing defence below to **all openings**. Run `bash early.sh` to check the missing early arrivals as well. The combined result also includes arrivals during the first six turns.

These are computer-assisted bounds. Each test has its own strategy. The C++ correspondence with the Lean rules has not been proved. None settles R2.H2 or asserts a win or draw from the starting position.

| Starting condition | Strategy | Result |
| --- | --- | --- |
| Standard initial position | 1...Nc6, adaptive replies | Black can avoid mate through White's 11th move, inclusive. |
| Standard initial position | 1...Nf6, adaptive replies | Black can avoid mate through White's third move landing on ranks 5–8, inclusive, however long the intervening play. If fewer than three such moves occur the defence continues throughout. |
| All of White's first six moves end on ranks 1–4 | 1...Nc6, 2...d6, 3...Be6, 4...Qd7, 5...Nf6, 6...Rc8 | Black can avoid mate through White's fourth move landing on ranks 5–8. White may delay those landings arbitrarily within the chess rules. |

A **landing** is any White move whose destination is on ranks 5 through 8 in standard coordinates. It includes a move within those ranks. It need not capture. Black's moves never count. The three rows use separate strategies. The last row and the supplementary proof use the same strategy until the first landing.

## Reproduce

Use GNU C++17, Bash, Python 3 and the Python package `chess==1.11.2`. This folder is self-contained. Run from here.

```bash
bash reproduce.sh certificates
bash reproduce.sh audit
bash reproduce.sh eleven
```

The first command checks the two bounds measured in landings, compares them with the recorded logs and independently validates the opening lists using Python. The second runs the validation sample. Both compile with an undefined-behavior sanitizer. The last command reruns the eleven-move search using five workers and approximately two GiB. You can reduce the table and worker counts with `CACHE_BITS=22 WORKERS=2 bash reproduce.sh eleven`. Search order and cache statistics can vary. A successful run must check all 445 prefixes.

## How to read the logs

Internally, exchange the colors and reverse the ranks. The defending Black pieces become side 0, on ranks 1–4. The attacking White pieces become side 1, moving first from ranks 7 and 8. This bijection preserves pawn direction, castling rights, en passant and all captures. For example, the log's `e7e5` is actually 1.e4. Only the table in `fortress.log` already uses standard coordinates.

* In `eleven.log` the first line gives the start time and prefix count. Each prefix line gives the Unix time, thread index, first and second White moves with the fixed Black reply omitted, success bit and cumulative counts of last-turn calls and local cache writes for that worker. The worker summaries give per-depth totals for calls to `attack`, calls after cache hits are removed, partial local tests, full local successes and failed defence attempts. The original run made **3,850,108,694** attack calls. This counts repeated positions and unsuccessful choices.
* In `landings.log`, the 20 rows give each first White move and the number of verified versus legal second moves after 1...Nf6. The final rows count successful local checks during search. They include checks along abandoned lines.
* In `fortress.log` each table shows the case in which White makes its first landing after the displayed number of Black moves. Read files a to h, ranks 8 to 5. A dash excludes the king square or a square unreachable from outside by the attack geometry. A digit gives the largest verified lower bound tried, including the first landing, capped at four. Zero means no bound from that test. The uniform four-landing result uses only the last three tables.

## Full-board recursion

The implementation extends the earlier `ChessBlackH2/survival` calculation. In `extended.cpp` verify 1...Nc6 on every opening and enumerate all legal second White moves. After those two White moves, there are nine more attacking turns to cover. At an attacking node, all legal moves must pass. At a defending node, some legal reply must pass or the position must be stalemate. At zero remaining turns, verify just that the previous attack did not checkmate. A mate on White's 11th turn is therefore included. The last relevant ply is 21. The result implies the finite variant with start index 23, since at ply 22 White is to move. The official index is 11801.

Automatic draws and draw claims are ignored. They can terminate the game with a nonloss for Black. A search that survives even without those exits is sufficient. The ordering preferences for Black's ordinary quiet moves test their origin, empty destination, any intermediate square, and king safety. Other moves use the full generator. The last-turn filter in `rules.hpp` retains direct checks, promotions, en passant, king moves including castles, and moves uncovering a sliding piece. A discovery requires removing the first blocker on a king ray with an aligned attacker. A direct slider check passing through the slider's previous square is covered by the same test. Every candidate is checked after the move. Cache hits require full key equality. Shared board entries are locked, store only verified successes and may be reused at shallower depths. Local caches are thread-local.

The new partial test removes individual certified landing squares from the attack list. After proving the outside case by a single safe reply, the program may additionally prove all arrivals on a given square by `entry`. It then retains every other possible landing square for full search. The speed filters on the number of squares and the bit mask in `testGroup` control only which sufficient tests are attempted. A skipped test leaves those moves for explicit search.

## The local argument

The core is a subset of the defender's half of the board. It contains every defending piece. Other squares may have arbitrary enemy occupancy. Inside the core, enemy pieces are absent except for up to two explicitly recorded intruders in the terminal tests.

1. `Home::safe` requires all knight-neighbor squares of the king and all queen rays from it up to and including the first known blocker to lie in the core. This covers pawn and king attacks as well. It separately checks attacks by the recorded intruders. Repositioning any external pieces cannot expose the king when this condition holds.
2. A local defence stays inside the core, treats holes as blockers, and checks safety again after the move. It never uses castling or en passant and, outside the explicitly checked opening path in `fortress.cpp`, never advances a pawn two squares. En passant by the attacker is excluded at the local search boundary. An attacking double pawn move ends outside the core and its castling moves both pieces outside.
3. For an incoming piece, the destination must lie on an unobstructed reverse queen ray from outside or admit a knight jump from outside. This includes adjacent king and pawn moves. `inbound` overestimates possible piece types, including all promotion choices. A king could not legally enter a square guarded by any known defender even if that defender is pinned.
4. To respond to an arrival, the defender may recapture and verify the continuation. A guarded landing could not have been a king move. Alternatively, delete the landing square from the core, remove its previous occupant, and make a safe quiet response. The attacker is now outside the smaller core. With two units remaining the defender may instead keep the intruder's type and square and choose a reply for that type. `one` checks the next arrival, internal relocation or departure, including promotion. At the final test `lives` proves either absence of check or existence of a legal evasion.

In the finite search `local.hpp` consumes one unit per White move. A move staying outside requires only one uniform response into a smaller depth. In the landing tests `coverage.hpp` uses separate executables and a different induction.

## Why waiting does not cost a landing

For a fixed core and a positive remaining budget, `Coverage::ok` handles every incoming attack using the smaller budget or the last-move test. `Coverage::hold` requires two such positions linked by a reversible non-pawn move, checked in both directions. Each time White stays outside, Black switches to the other position without spending budget. A move entering the core strictly decreases the budget, even if it is a noncapture. If the core has shrunk, a White move to a deleted square counts as an actual landing but need not consume a unit locally. This can only extend the defence.

With one intruder retained and one unit left, `Coverage::last` requires both waiting positions to pass the final test with and without that intruder. If it departs the core, the defender can keep shuttling with the intruder absent. The path is still free and the resulting position is safe. If it moves within the core, or another piece enters, that is the last required landing. Thus arbitrarily many intervening outside moves are covered. No indefinite waiting is required once a draw ends the actual game.

**Unconditional three-landing test.** `landings.cpp` checks 1...Nf6 and every second White move. It counts every landing from the start. In the concrete opening, all legal White choices are tested. Black must exhibit a legal reply remaining in its own half. By Black's fourth turn the search must reach a proven waiting pair or have already survived the last required landing. The depth limit cannot produce a success without that certificate. All 445 prefixes pass.

**Conditional four-landing test.** If White remains in its half for six turns, no White move changes any occupied square on the defending side. `fortress.cpp` checks Black's six-move route for internal legality and safety regardless of outside occupancy. At the first landing `Coverage::ok` handles all destinations with four units. If White waits again, Black plays ...h5. There can be no en passant capturer since White has no piece in the defending half. On further outside moves Black shuttles ...Rh6 and ...Rh8. The program checks all three configurations for the four-landing bound and checks the reverse rook move. This argument has no ply horizon.

## Independent tests and limits

`validate.py` reconstructs all legal openings in standard coordinates with Python, confirms the two fixed replies and compares all 445 eleven-move prefix identities and the 20 per-opening counts in the other test. `audit.py` compares the full-board move lists and shallow minimax with Python on 5,592 test evaluations covering 174,746 legal moves, including 388 promotions, 126 castlings and 38 en passant captures. It checks the full-board search. It does not independently prove the universal local argument, or exhaustively test all internal branches. The correspondence between executable checks and the official chess definitions remains outside Lean.
