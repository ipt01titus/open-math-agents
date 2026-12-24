# Two-capture regression

Run in this directory with Python 3 and the PyPI package `chess==1.11.2`. Leave assertions enabled.

```sh
(python3 -B regression.py && python3 -B local.py) > actual.txt
diff -u results.txt actual.txt
```

The Python code transcribes the strategy in the adjacent Lean files. Counts refer to move sequences, with squares named from the defender's side as if White. Black positions are reflected in rank and colors reversed. The two example game transcripts retain their original coordinates.

* `regression.py` replays both old queen-and-knights mating lines and verifies the forced penultimate capture, mate on capture two and the new deviation. It enumerates all opposing legal moves through the defender's second turn and the next opposing turn. Every hostile first capture must have the prescribed legal recapture. Where an enemy first enters an empty protected square, it checks our interception and all opposing replies for one more turn. It tests the opening placement, knight and d-file conditions and specifically checks that d1 is unattacked immediately after d2xe3. The final d-file count records candidate enemy replies on these branches.
* `local.py` checks all 15 modes with both rook locations, including combinations that need not occur. It generates single enemy pseudo-legal entries from every outside square with every piece kind. Synthetic boards need not have both kings. The test deliberately ignores enemy pins and possible mutual obstructions. It excludes knight origins attacking d3 or f3 in modes 3 and 4 and d1 entries in mode 13. The opening enumeration checks the grounds for these exclusions in reachable early positions. It checks each normalized entry once per mode, rook location, destination, kind and capture status, with a reflected check of the move geometry. Quiet replies are tested once per layout. For each reply or safe second hit, the test adds each possible outside attacker one at a time and tests king safety. Friendly paths are checked to remain inside the protected area.

These are finite regression checks. They do not enumerate full games after a quiet e3 or prove induction, draw rules or a game-theoretic result. The Lean proof handles the unbounded choice of opposing moves.

## Third capture

`python3 -B third.py | diff -u third.pgn -` replays two additional illustrative lines, with either colour defending. Each game follows the table and the quiet moves in the proof through the second capture. The third capture mates. Recapturing with the f-pawn was also legal. These lines demonstrate the limit of one policy and do not determine the three-capture test from the initial position.
