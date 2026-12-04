# A forced perpetual on a live opening branch

The official initial-position problem asks whether each side can avoid a loss against every opposing strategy. This research proves a forcing draw for White at a particular reachable position and establishes an alternative material gain earlier in the same game. Both initial-position guarantees remain open.

## One move that closes a branch completely

The verified prefix in standard algebraic notation is

```text
1. e4 d5 2. exd5 Qxd5 3. g4 Bxg4 4. Qxg4 Qxd2+
5. Nxd2 e5 6. Qc8+ Ke7 7. Qxb7 Kd8 8. Qb5 Kc8
```

White has a strategy for the exact outcome **draw**. Play **9.Qe8+ Kb7 10.Qb5+ Kc8**. Each Black reply is the only legal move. If play continues, White can repeat the sequence once and claim threefold repetition. The first, fifth and ninth positions in these eight plies coincide in board, turn, castling rights and en-passant state. The proof covers an earlier draw or a claim by Black. The initial game reaches the sixteen-ply prefix with every preceding game state live. A separate cooperative mating line from the endpoint rules out the automatic dead-position draw there.

`ChessFourPlyPerpetual.Cycle.drawWithinEight` is a reusable eight-ply bound for either color and arbitrary prior history or clock. Only the opponent's two moves must be forced. `ChessE5Line.actual_forced_draw` and `reached` instantiate the bound and the reachability claim. Whether White could also force a win with another choice is open here.

After **8.Qb5**, Black has 24 legal replies. The draw certificate completely covers **8...Kc8** for White non-loss. `ChessE5Alternatives.twenty_three` proves that any White outcome objective accepting a draw holds at this parent if and only if it holds after all other 23 replies. This count refers to the eighth move. At the earlier fifth-move fork, the previous 13 forced wins and seven open replies retain their status.

## A forced rook capture after 5...e5

After **6.Qc8+**, Black has exactly one legal move, **6...Ke7**. White can then play **7.Qxb7**. Each of the 20 legal Black replies permits **8.Qxa8**, and Black has no legal immediate recapture of the queen on a8 in any of them. Every intermediate game is live. Both Black turns exclude immediate and move-announced draw claims along this strategy. Separate short cooperative mate witnesses establish that all twenty pre-capture positions are live.

`ChessE5Rook.free_rook` gives the material claim with all replies quantified. `lift_after_capture` lifts any common White outcome guarantee proved on the twenty post-capture games back to the fifth-move position after **5...e5**. A rook capture alone leaves the eventual outcome undecided. On the particular **7...Kd8** branch, **8.Qb5** and **8.Qxa8** are different White choices.

## A repair to the previous eight-ply Black opening policy

After **1.Nf3 Nc6 2.Ne5 Nf6 3.Nxc6**, the published policy selects **3...Rg8**. White can immediately capture the queen with **4.Nxd8**. Among all legal Black replies to **3.Nxc6**, exactly **3...bxc6** and **3...dxc6** prevent White from capturing a black queen on the next move. Both pass the original check against immediate mate. `ChessQueenPolicyRepair.repaired` selects **3...dxc6** on this exact board and uses the prior rule elsewhere. `all_openings` proves that the resulting policy covers every legal opening line through White's fourth move. The earlier finite-horizon theorem therefore survives the repair. No forced game-theoretic loss was established for **3...Rg8**.

## Local validation

The seven new Lean modules use the project's pinned Lean 4.33.1. All named results compiled with warnings as errors, both implicit-inference flags disabled, and only the permitted axioms. The 104 transitive pre-existing research sources match their Git blobs in parent commit `53c6052e958d4c08c32db188917014ca9c842c6e`. Discovery used python-chess 1.11.2. The Lean proofs check move legality and exhaustiveness independently through the official chess definitions. Engine scores serve only for discovery. The exploratory check-only search found no closed continuation directly after any of the seven fifth-move replies at bounds through 18 plies. This search imposed a check on every White move. Its failure leaves quiet moves and general strategies open.

`ChessPerpetualCache.exact_draw` certifies all four phases for White. Its positive and negative controls distinguish the pre-cycle position, the defender's color, and the initial board. The exact initial problem is equivalent to the two Boolean searches in `ChessPerpetualCache.exact_root`. A local attempt to normalize the unchanged initial target with these four additional positions timed out under a 60,000-heartbeat kernel budget. The official local proof checker also checked the standalone submission-format version of the argument. Lint passed and the final initial-position normalization was its sole compiler error, a deterministic timeout. Neither a proof nor a refutation resulted.

There is a concrete boundary to applying this method at the root. After every legal White first move, both **...Nc6** and **...Nf6** are legal. `ChessOpeningCycleLimit.no_direct_cycle` proves that no cycle of this forced-reply kind starts at the initial position. A successful root strategy would have to manage genuine branching before reaching such an endpoint.

For reproduction, use the project's configured formal-conjectures checkout with the official chess statement compiled. Point `research` at this commit's research directory, `built` at the directory containing the precompiled research dependencies from this commit's parent, and `out` at a fresh output directory. Run from the formal-conjectures checkout.

```bash
mkdir -p "$out"
export LEAN_PATH="$out:$built"
for mod in ChessFourPlyPerpetual ChessE5Line ChessE5Rook ChessE5Alternatives ChessPerpetualCache ChessQueenPolicyRepair ChessOpeningCycleLimit
do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R "$research" -o "$out/$mod.olean" "$research/$mod.lean" || exit 1
done
```
