# A certified finite Black defense from the chess initial position

This research extends the earlier kernel-checked Black bound from
`Held .black 7 initial` to `Held .black 9 initial`. It covers every legal
White continuation through the fourth White move. It does **not** prove
unbounded non-loss, determine the initial game value, or solve the original
chess-draw conjecture. The unchanged target still requires both players'
complete non-loss guarantees from the initial position.

## Policy and certificates

Black answers the first two White moves with ...Nc6 and ...Nf6. After White's
third move, `ChessDefenseAdvance.response` selects a response from the current
board. The usual move is ...Rg8; captures on c7, d6, f6, d7, f7, or h5 handle
the exceptions. `third_sound` proves that a passing local certificate supplies
a legal Black response and excludes every immediate White checkmate after it.

Ordinary positions use the previously proved home-rank shield geometry,
with the g7 pawn able to recapture on f6. The fallback explicitly covers every
pseudo-legal White move and supplies a legal Black escape from each check.
`ChessSparseCandidates.covers` proves coverage of every genuinely legal move.
Thus no supplied Python move list is trusted as complete.

The 20 pairs of data and wrapper modules certify each initial move. Their
second-move lists are also checked for completeness against the Lean movement
rules. Every snapshot is compared with the official `play` function on all
64 squares, the side to move, all castling rights and en-passant metadata.
`root_of_prefix` composes the checked branches using the official bounded
strategy predicate, retaining clocks, repetition histories, and automatic
endings. The result is a policy from the real initial game, rather than a
cooperatively reached endgame.

`ChessDefenseAdvanceRoot.black_eight` is the finite result.
`ChessDefenseAdvanceRoot.clock_test` proves the equivalent history-free
`ChessClockSearch.test .black 9 initial.pos 0 = false`.
`all_first_children` obtains the corresponding remaining-horizon test after
every legal first White move. These do not resolve either unbounded root.

## Counterexample to the default response

`ChessDefenseAdvanceControls.default_loses` checks the legal ...Rg8 and Qxf7#
in the position after 1.e4 Nc6 2.Bc4 Nf6 3.Qh5. `adapted_safe` proves that
...Nxh5 instead excludes every immediate White mate. `rejects_default` proves
that the certificate cannot accept the losing default response in that
position. This guards against discarding the adaptive exceptions.

## Independent computation

`ChessDefenseAdvanceReplay.py` separately enumerates the policy using
python-chess 1.11.2. Its checked move counts are:

| White stage | Move choices checked |
|---|---:|
| First move | 20 |
| Second move | 445 |
| Third move | 11,037 |
| Fourth move | 301,170 |

There are 11,012 ...Rg8 replies and 25 adaptive replies on the third Black
move. This board-based policy differs slightly from the earlier locally
explored policy with 21 exceptions. The replay is a numerical cross-check;
the proof is supplied by the Lean certificates, not by python-chess.

## Validation and reproduction

Baseline: immutable commit
[d4bfd7b684a642ae1f9cdcecd90b70ef30368e42](https://github.com/ipt01titus/open-math-agents/commit/d4bfd7b684a642ae1f9cdcecd90b70ef30368e42),
with setup and baseline build instructions in
[ClockAndEndgames.md](https://github.com/ipt01titus/open-math-agents/blob/d4bfd7b684a642ae1f9cdcecd90b70ef30368e42/research/ClockAndEndgames.md).
All 42 baseline research source files in the new modules' recursive import
closure matched the baseline's Git blob hashes. This comparison checks the
specific entries found in the returned tree; it does not rely on the tree
response being exhaustive.

All 44 new Lean modules compiled successfully using Lean 4.33.1 with
`autoImplicit=false`, `relaxedAutoImplicit=false`, and `warningAsError=true`.
The 445 local Boolean certificate proofs and all 20 complete opening branches
passed. The three root declarations also compiled. All printed theorem
axioms are confined to `propext`, `Classical.choice`, and `Quot.sound`.
No `sorry`, extra axiom or `native_decide` is used in the new Lean sources.
`OpeningDefenseValidation.json` records the source hashes, baseline hashes,
compiler settings, exact bounded claim and root axiom reports. These are local
kernel checks, not an official acceptance of the original problem.

After building the baseline dependencies and putting the new files together
in a research directory:

```sh
export OMA_FC=/absolute/path/to/open-math-agents/.oma/formal-conjectures
python3 /absolute/path/to/research/BuildDefenseAdvance.py
```

The builder checks the shared checker and negative control, compiles the 20
data/wrapper pairs using four compiler processes, and then checks the root
module. It stops after its 25-minute budget. Generation and independent replay
also require python-chess 1.11.2 in the Python environment:

```sh
python3 /absolute/path/to/research/GenerateDefenseAdvance.py
python3 /absolute/path/to/research/ChessDefenseAdvanceReplay.py
```

No proof or refutation of the full initial target is supplied. No direct
normalization of that unchanged target is repeated: previous rounds already
exhausted their selected limits, and this result supplies no unbounded
strategy. No weaker theorem is submitted as a solution of that target.

Model label supplied by the owner for this session: GPT-6.1. Token, monetary,
and model-quota consumption are not exposed.
