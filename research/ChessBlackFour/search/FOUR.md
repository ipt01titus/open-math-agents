# Four White landings from the ordinary starting position

Black has a defence against mate through White's fourth move ending on ranks 5–8, inclusive. There is no restriction on the number of moves in between. If White reaches fewer than four such landings, the defence covers the entire play. This computer-assisted result uses the local argument in README.md, including the checked waiting pairs. It has no Lean formalization.

After each White move staying in White's half, until the first landing, Black follows the fixed path

1. ...Nc6
2. ...d6
3. ...Be6
4. ...Qd7
5. ...Nf6
6. ...Rc8

An earlier landing switches Black immediately to a verified continuation for that position. If the first six White moves stay outside, use the four-landing defence of `fortress.cpp`. Consequently the separate computations are compatible. Black makes the same choices at every shared prefix. The three-landing calculation using 1...Nf6 and the eleven-turn calculation are separate.

Run `bash early.sh` here to check `fortress.cpp`, the five cases in `early.cpp` and an independent Python count. Use the same dependencies as for `reproduce.sh`, without defining NDEBUG. The C++ recursion can take several minutes.

| White turn of first landing | Prefixes with only outside moves before this turn | First-landing moves, counted with their prefixes |
| --- | ---: | ---: |
| 2 | 20 | 24 |
| 3 | 421 | 1,006 |
| 4 | 9,354 | 32,221 |
| 5 | 217,800 | 960,117 |
| 6 | 5,262,150 | 27,355,159 |

The first White turn admits no landing. The five further cases cover **28,348,527** prefix and landing combinations. The independent count uses Python chess in standard coordinates. It checks legal openings, legality of the prescribed replies up to 5...Nf6 and counts per turn. It does not check every subsequent continuation.

## Search details

* `groups` checks the six prescribed replies inside the defending half with arbitrary outside occupancy. For each stage and destination it tries `Coverage::accept` with budget four, before considering the actual attacker's type or location. All destinations not proved by that call are retained for further testing.
* `test` enumerates all legal White choices before and including the first landing at the chosen stage. Earlier and later landings belong to other stages. The fixed path is independent of which later branch occurs.
* On a first landing without a direct local proof, `calc` and `actual` try partially certified replies. The defender recaptures or deletes the arrival square and makes a quiet internal move. Either way the new local board contains all defending pieces. If the next White move ends outside the new core, the defender has a quiet reply leading to a waiting pair for three further landings. Any next move into the core consumes one more landing. Each destination is either covered locally at budget three or examined explicitly at budget two after the move. Dropping a candidate with more than eleven unresolved target squares can only remove an attempted shortcut.
* If those tests fail, `reply` searches the full board with budget three after the first landing. All attacking turns quantify over legal moves. Defensive turns require a legal choice, except at budget zero, where the last attack must have failed to mate. A positive budget decreases only on another landing. At the concrete depth limit the program must reach a valid local certificate or have already survived the required fourth landing. This makes the concrete search allowance independent of the duration of actual play.
* The `quick` cache stores tests with no retained intruder. The one-intruder case at budget one bypasses that cache. `hints` only orders candidate replies. `exact` requires equality of the entire board and budget, including castling rights and en passant. A certificate reached in fewer concrete moves remains valid with a larger search allowance. The extra budget-two screen on budget-three local attempts only suppresses candidate proofs.

This result does not imply a bound in numbers of captures. In particular a knight retreat within Black's half counts as a landing. The proof does not cover subsequent play after the fourth landing.
