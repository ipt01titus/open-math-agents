# Why the two-capture rook shuttle has to change before contact

For either defending color, the exact setup and waiting moves used by the
two-capture strategy admit the same short trap. With Black defending, play

> 1. d3 Nh6 2. Bg5 Nc6 3. Nc3 e6 4. Nd5 Rb8 5. Nf3 Ra8 6. Nd4 Rb8
> 7. Nb5 Ra8 8. Nbxc7+ Qxc7 9. Nxc7#

The bishop covers e7 and both knights attack c7. Either knight may move
first. Every earlier attacking move lands outside `TwoCapture.inside`. On
entry the only legal move is ...Qxc7. By then the other knight can take
the queen with mate. The White-defense version starts 1. Nh3 d6 and
interchanges the ranks and colors. White takes one extra waiting turn.
See [all four games](TwinTrap.pgn).

## Lean results

Build `TwinTrapBase.lean` after `OwnOpening.lean`, then `TwinTrap.lean`, `RepairBase.lean` and `Repair.lean`.
The namespace is `OwnCaptures.Twin`. The finite checks use `decide +kernel`.
All four files print axiom dependencies.

* `approach`, `atShell` and `live` check the setup, invariant, legality and
  absence of early termination or draw claims. `unique` verifies the forced
  response. `defeat` proves that the attacker can force a win.
* Immediately before the first capture, `pre` and `thresholds` give exact
  cutoffs of one defender capture and two total captures. The bounds of
  two defender captures and three total captures already fail there.
* `no_extension` rules out protocols keeping the prescribed moves through
  the first enemy landing inside the protected zone, even with arbitrary
  play after that landing. A change to the response table alone cannot
  give two defender captures or nonloss.

* [RepairBase.lean](RepairBase.lean) checks both the immediate and delayed
  second capture against every legal reply. [Repair.lean](Repair.lean)
  proves `turning_point`. The two-own-captures property is true one move
  before contact at the decision to play the last rook move and false
  immediately after that move.

These results concern a specific defense. They leave the two-own-capture question
from the initial position with unrestricted defensive play open.

## Independent chess test

Run `python3 verify_twin.py` with `chess==1.11.2` and assertions enabled.
The script checks every ordering respecting the three attacking move
chains d3–Bg5, Nc3–Nd5, and Nf3–Nd4–Nb5. There are 210 orders per game,
840 in total. Each yields the same position up to move counters and the
same forced ending. These permutations are a Python test. Lean checks
the four histories in the PGN.

The script also tests an earlier intervention in the four PGN lines.
Replace 7...Ra8 by 7...Qxg5, or 8.Rb1 by 8.Qxg4 with White defending.
There are 35 legal replies. The defender can immediately capture again
after 33 of them. Against either knight check, the king can move to the
vacated queen square. All 31 or 33 legal continuations then allow a second
capture. The Python test checks the move counts independently of the Lean proof.
The guarantee ends on the second capture.
