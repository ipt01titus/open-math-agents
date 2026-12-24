# Defence up to and including the first capture

This note gives a human argument and a separate local geometry test in Python. The test does not invoke Lean or solve the position after the capture.

## The policy

Describe the defending side as White. For a Black defender reverse ranks and colours. Play Nh3 and then shuttle the other knight between b1 and a3. When a checking knight lands on d3 or f3, immediately take it with the c2 or g2 pawn respectively. Stop on the first capture by *either* player. A checking capture on the boundary requires a legal reply to show that it was not mate.

For White the starting Nh3 is legal. For Black none of White's twenty initial options is a capture or check, and Nh6 is legal after each. The two sides need not follow these policies simultaneously.

## Induction

Consider any live position just before an enemy turn, after the defender's first move and before any capture. The defending pawns stand on rank 2. The defending knight on h3 remains there. The second knight is on b1 or a3. Every other defending piece is at home, and the defending king is safe on e1. The enemy may occupy ranks 3 to 8. On ranks 1 and 2 its only possible units are knights on the vacant squares b1 or g1.

The restriction on enemy units holds initially. No enemy can occupy rank 2 without a capture. Sliding pieces cannot cross it. A king or pawn would have to pass through it. Enemy castling remains on rank 8 and cannot give check through the intact wall. En passant against a defending pawn is unavailable because none of those pawns has moved. Thus a quiet enemy move preserves the restriction. A knight already on rank 1 may of course jump out again.

While the wall is intact the three central pawns obstruct every sliding ray from above. On the first rank the friendly queen on d1 and bishop on f1 block both lateral rays. A quiet check therefore requires a new enemy knight on d3 or f3. Only one can be present as neither could previously check the safe king. The prescribed pawn capture removes it and keeps all five blockers. If there is no check, the shuttle always has a destination free of friendly pieces. Any opposing occupant can be captured. It cannot be the opposing king as the moving knight already attacks the destination. Moving the knight exposes none of the five rays. These replies either make the first capture safely or restore the invariant.

For an enemy first capture, only the capturing piece could check. A capture replaces the captured piece on its square. It does not open a ray through that square. A different slider cannot have been hidden behind the moving enemy, since the five friendly blockers were present before the capture and each of the five squares remains occupied. The same occupancy argument rules out discoveries from arbitrary distant support. An enemy king cannot legally capture adjacent to e1. Checking captures and responses are therefore as follows.

| Enemy checking capture | One safe legal response |
|---|---|
| Knight on c2 | Qxc2 from d1 |
| Knight on g2 | Bxg2 from f1 |
| Bishop, queen or pawn on d2 | Qxd2 from d1 |
| Rook or queen on e2 | Qxe2 from d1 |
| Bishop, queen or pawn on f2 | Nxf2 from h3 |

The recaptures replace any lost central blocker. If the queen vacates d1, the bishop on c1 remains. If the bishop leaves f1, the g1 square is empty or occupied by an enemy knight and the friendly rook still occupies h1. No lateral attack is exposed. Each reply is a single step or knight jump, so extra enemy pieces cannot obstruct it. The king never moves onto a defended square.

A game that ends by a draw or the defender winning before a capture is already safe. If neither happens, the first capture cannot mate the defender, regardless of preceding length. This gives no guarantee against mate on a later move.

## Independent finite test

Run `python3 -B wall.py` with the Python package `chess==1.11.2`. Output from the run is in `result.txt`. The two knight layouts and all tested coordinates are reflected for Black. Per colour the enumeration includes 4,603 quiet and 590 capturing enemy moves, collapsing to 659 local endings. It checks 180,305 placements of a possible additional attacker and 6,664 legal reply cases against such placements.

The script uses local partial boards. For each moving enemy unit, it omits other enemy pieces and enumerates its pseudo-legal moves, disallowing adjacent kings. This overcounts because pins of the enemy mover and the positions of other enemy pieces can restrict movement. Castling and en passant are handled by the argument above. To test discoveries and pins, the script inserts each potential other attacker separately. Removing all other enemy units cannot hide a line attack by the retained unit. Unmoved enemy knights on d3 or f3 are excluded as they would already have checked the defender before the enemy turn. The script permits even impossible material and support configurations elsewhere, including an extra unit on the vacated source square. A negative control allows a forbidden enemy rook on g1 with a knight checking from g2. This would pin the bishop on f1 and the test detects mate.

The full induction and the extension from individual attackers to arbitrary reinforcements are mathematical arguments. The Python run verifies the finite local cases only.

## Stronger response test and exact limitation

The local test additionally permits this stronger policy. Whenever an enemy arrives at d3 or f3, capture immediately with the c2 or g2 pawn, even if the arriving piece is not a knight. On any arrival at c2, d2, e2, f2 or g2 the same response listed in the table is legal even if the arrival does not give check. All seven squares are directly guarded, so an enemy king cannot legally arrive there. Otherwise, when continuing the pre-capture shuttle, take the enemy occupant of the intended b1 or a3 square if present. The same ray argument applies. The script checked 12,731 additional nonchecking response cases per colour beyond the 6,664 checking cases.

The first capture boundary is sharp for this policy. Run `python3 -B limit.py` to replay the following games, also recorded in `limit.txt`. The unique legal reply to the penultimate check makes the first capture. The e-pawn is pinned by the queen, and the next capture is mate. Neither player has an earlier draw claim.

* White defends with 1. Nh3 e5 2. Na3 Qg5 3. Nb1 Qe3 4. Na3 Nc6 5. Nb1 Nb4 6. Na3 Nf6 7. Nb1 Nh5 8. Na3 Nf4 9. Nb1 Nbd3+ 10. cxd3 Nxd3#.
* Black defends with 1. e4 Nh6 2. Qg4 Na6 3. Qe6 Nb8 4. Nc3 Na6 5. Nb5 Nb8 6. Nf3 Na6 7. Nh4 Nb8 8. Nf5 Na6 9. Nbd6+ cxd6 10. Nxd6#.

These lines refute extending the prescribed policy through the second capture. They do not prove a forced win against unrestricted defence.
