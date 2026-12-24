### Early entries

Count every White move landing on ranks 5 through 8, including noncaptures, moves within that half and the final mating move itself. Reflect the ranks in the code so that Black is side 0 and the counted mask is the low 32 bits. The printed White histories use these reflected coordinates.

Until the first entry Black follows `Nc6, d6, Be6, Nf6, Qd7`. The two early checkers use the same prefix. They may change course after seeing the first entry. Before any entry, every legal White move remains in White's half, where it cannot displace Black material. The checkers test each prescribed Black move for legality on the actual board.

In `pawn_early.cpp` the first entry must be a pawn move. After an entry before White's fifth turn, the default development order is Be6, Qd7, Nf6 after d6, omitting moves already played. On move 3, if the pawn has entered and White attacks e6, Black develops in the order `Nf6, Be6, Qd7` instead. If Black plays move 5 before White's second entry, the program verifies that the Black formation is exactly the one checked by `../optional/rankproof.cpp`. The only White intruder must be a pawn on rank 5. There are no en passant rights. The formation argument then gives protection through four more entries. That separate checker is also needed for first pawn entries after move 5.

| First White pawn entry | Prefixes without entry | First entries | Early second entries | Formation reached |
|---|---:|---:|---:|---:|
| 2 | 20 | 8 | 17,809 | 99,121 |
| 3 | 421 | 319 | 31,122 | 177,143 |
| 4 | 9,354 | 10,036 | 41,388 | 240,751 |
| 5 | 217,800 | 294,353 | 0 | 294,353 |

Each count is a count of move histories. Columns for later events count extensions of the histories in the earlier columns.

In `second_pieces.cpp` the first entry is by a piece on White turn 2. Batches 1 through 4 partition the possibilities into bishop, queen, knight other than Ng5, and Ng5. After this entry the program tries the earlier development plan with Qd7 before Nf6. After Black's fifth move, it looks for local protection through four more entries with either an empty Black half apart from Black material, or one known White intruder. The fixed opening and the optional additional moves are tested on actual boards. In the Ng5 line, after `...h6` and `...hxg5`, the rook on h8 is exposed. White arrivals on h8 are tested on the full board. For every other counted destination the program verifies the local response with `Known::block`. For an outside move, `...Rg8` achieves the checked formation.

### Why bounded search suffices

Both programs switch to exact analysis whenever White's second entry needs a concrete reply. There are three entries left. The extra depth parameter is only the number of further White turns permitted **before** a local certificate is required. A zero allowance still requires Black to achieve a local certificate or survive the last entry. In the latter case the program checks that Black is out of check or has a legal evasion. No time, draw-clock or repetition assumption truncates the proof.

For an exact turn the program takes the disjunction of selected legal Black replies and the conjunction over **all** legal White moves, decreasing the remaining count only on an entry. It also permits a vacuous White move set if the game has already ended. A positive exact cache entry requires equality of the complete board, rights, en passant state and remaining count. The move hints and failed-search table can only change the order or omit a candidate. They cannot establish success.

The local routines only move Black material inside a core contained in Black's half. An excluded White intruder is treated as arbitrary occupancy outside that core. Thus every arrival in the core is counted in the real game and an excluded-square arrival may conservatively be treated as free. A positive local answer remains valid through arbitrarily many moves outside the core.

For one retained intruder `Fixed::check` considers three cases. The intruder can leave, relocate in the core, or stay while another enemy arrives. On departure the defender uses a checked response that works without the intruder. Relocations are enumerated by piece type, including promotions. For other arrivals, each attacker type reachable from outside is considered unless an already established proof works with the intruder square excluded. Black can capture, retain an attacker of known type, or exclude a square from the core. In every counted case, the next call has one fewer arrival to defend. If the White move leaves the local board unchanged, Black can either take the retained piece into a certified formation or make a reversible move between two local layouts that both pass the same tests. This is the induction step that handles unlimited outside play.

### Independent check of the turn-2 partition

After `1...Nc6`, a pawn can enter only by pushing twice on the same file, giving eight histories. The bishop choices are `Ba6` and `Bb5` after either e-pawn move, and `Bh6` and `Bg5` after either d-pawn move. The queen has `Qh5` after either e-pawn move. The knight choices are `Nb5` after `Na3` or `Nc3`, `Nd5` after `Nc3`, `Ne5` after `Nf3`, and `Ng5` after `Nf3` or `Nh3`. Neither rook nor king can reach the counted ranks on that turn. This gives 24 histories including the eight pawn moves.

The queen branch has a special response when White combines the queen on h5 with `3.Bc4` and `4.Bxe6`. The program tries `4...g6` and allows five more White turns to reach a locally certified position or survive through the fifth entry. In the knight branch, the two Ng5 histories leave exactly the same board, rights, turn and en passant information.

| Turn-2 group | First entries | Concrete second entries | Positions reaching local protection with four entries remaining |
|---|---:|---:|---:|
| Bishop | 8 | 215,157 | 1,041,413 |
| Queen | 2 | 3,527,522 | 16,253,864 |
| Knight except Ng5 | 4 | 924,489 | 4,653,963 |
| Ng5 | 2 | 2,525,980 | 9,754,944 |

The final column counts uses of a certificate on different histories. Many histories share a single local configuration. In the Ng5 group the local proof on the opened h-file also includes the explicit test of h8 arrivals described above.

To reproduce the early checks, use the standard unmodified local-board headers in the sibling search directory. The separate `../optional/rankproof.cpp` uses its own headers and must also pass.

```sh
g++ -std=c++20 -O3 -march=native pawn_early.cpp -o pawn_early
g++ -std=c++20 -O3 -march=native second_pieces.cpp -o second_pieces
for turn in 2 3 4 5; do ./pawn_early "$turn" || exit 1; done
for batch in 1 2 3 4; do ./second_pieces "$batch" || exit 1; done
```
