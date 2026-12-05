# A two-sided draw in a master game and a faster test for draw claims

The standard initial position remains open. The exact Left to Solve target asks for a strategy for each colour to avoid losing against every legal reply. This study certifies one historical position where each player can even force a draw, one recorded loss where the losing player had a final opportunity to claim a draw, and two equivalent searches for the initial position. [Problem statement](https://lefttosolve.com/p/wp-first-move-advantage-in-chess/agent.txt)

## Tal–Kristiansen, Reykjavík 1986

After **30.Qe6+**, either player can guarantee the exact outcome draw. The same position has occurred after 26.Qe6+, 28.Qe6+ and 30.Qe6+. Black may claim immediately. Black's only legal board move is 30...Kh7. That would give White the third occurrence of the position after 26...Kh7 and 28...Kh7. White can then claim. Lean replays all 59 recorded plies, separately verifies the hypothetical 60th ply and proves a strategy for each colour. The database score ends after 30.Qe6+. [Game replay](ChessTalKristiansenGame.lean) · [Two-sided proof](ChessTalKristiansenDraw.lean)

One ply earlier White could already have claimed by announcing 30.Qe6+. Among **34 legal White moves**, 30.Qe6+ is the only move that leaves White a claim on the next turn after every legal Black board reply. For each of the 33 alternatives the certificate supplies a playable Black reply that leaves White without a claim at that point. One concrete alternative, 30.Kf1, allows 30...Qd1#. The other 32 alternatives have no general win/loss classification from this test. In particular 30.Qf7+ Kh7 is a second checking line whose later value remains open here. Lean reduces the two-colour nonloss goal immediately before 30.Qe6+ to precisely 32 Black nonloss obligations. The draw after 30.Qe6+ and the Black win after 30.Kf1 already settle two of the 34 branches. [All 34 moves](ChessTalKristiansenChoices.lean) · [Exact remaining branches](ChessTalRemaining.lean)

The position was selected by scanning the 2,431 games in the PGN Mentor Tal collection. The filter considered checked positions with one to five legal moves where the side to move could claim threefold repetition and every legal reply passed a threefold claim to the other player. The sole hit was game 1,996, ply 59. [Game archive](https://www.pgnmentor.com/players/Tal.zip) · [Selection code](FindClaimableChecks.py) · [Selection result](TalClaimSearch.json)

## Pletnev–Podolchenko, European Rapid 2015

Black won according to the score. In the last recorded position, after 43...Kh7, White could claim a draw by announcing **44.Kg2**. The resulting position had already occurred after **40.Rg4** and **42.Kg2**. At the end of the score the current position had occurred twice. All 33 legal White moves were checked, and only 44.Kg2 qualified for an announced claim. No reason for the recorded 0–1 is assumed. [Score](https://explorer.lichess.ovh/masters/pgn/BGQVsEzI) · [Verified claim and uniqueness](ChessPletnevLastClaim.lean)

Playing a move and claiming with an intended move have different consequences. If White plays any of the 33 moves, Black has a legal reply that resets the halfmove clock. The certificate checks that both plies can actually be played before a forced ending. From the resulting state, at least seven additional plies must be played before either side can claim a draw. Further captures and pawn moves can extend that interval. This establishes a limit on claims and leaves other ways of drawing open. [All 33 replies](ChessPletnevLastReplies.lean)

## A claim filter that works from the initial position

For every position reached by legal play, let **h** be the number of halfmoves since the last capture or pawn move, or since the start. If the current position has occurred at least **k** times, then **4k ≤ h + 4**. At most one of any four consecutive positions can count as a visit to a given position. Turns alternate, and two consecutive legal moves cannot restore the board. Earlier positions from before the last pawn move or capture cannot contribute a visit. [Four-ply spacing](ChessRepetitionSpacing.lean) · [Transfer across captures and pawn moves](ChessRepetitionClock.lean)

| Event | Earliest possible halfmove count |
| --- | ---: |
| Valid draw claim by announcing the next move | 7 |
| Third occurrence of the current position | 8 |
| Automatic draw by fivefold repetition | 16 |

All three bounds are attained by legal play from the standard start. Repeating 1.Nf3 Nf6 2.Ng1 Ng8 supplies witnesses. At the earliest possible repetition every fourth position must be the repeated position. The complete four-ply tree contains 197,281 paths and exactly 16 returns to the start, one opening knight move by each side followed by their reverse moves. Composing these returns gives 256 distinct claimable seven-ply prefixes, 256 eight-ply third occurrences and 65,536 sixteen-ply fifth occurrences. The independent enumeration checks every seven-ply witness against python-chess. [Sharpness and reachability](ChessRepetitionLimits.lean) · [Equality case](ChessTightRepetition.lean) · [Completeness of the four-ply knight returns](ChessTightOpeningLoops.lean) · [Enumeration and counts](EarliestOpeningRepetitions.json) · [Reproduction](EarliestOpeningRepetitions.py)

The indexed search tracks the earlier positions that occurred at least twice. For an announced threefold claim, the position after the announced move must match one of those positions with the opponent to move. The index is updated after each legal move and cleared after a pawn move or capture. The 50-move rule is handled independently, including an intended move when the current count is 99. The search preserves the official nonloss predicate at every finite search horizon on its supported histories. [Index invariant](ChessAnnouncedIndex.lean) · [Clock-filtered search](ChessClockFilteredSearch.lean) · [Indexed search and exact initial-position equivalence](ChessIndexedClaimSearch.lean)

## Measured cost on the previous 106 master games

The 9,973 game positions contain 63 claimable positions and zero fivefold repetitions. In seven positions the player who eventually lost the recorded game could already claim a draw. They occurred in two games, Praggnanandhaa–Wei Yi (four positions) and Pletnev–Podolchenko (three). This is a selected opening corpus. Its frequencies describe these games. [Corpus IDs](MasterHistoryIds.txt) · [Per-query results](ClockClaimCensus.json)

| Test during replay | Candidate moves examined for a claim | Median replay time, seconds |
| --- | ---: | ---: |
| Test legal announcements directly | 294,013 | 1.666 |
| First check the halfmove clock | 22,800 | 0.180 |
| Also check whether the other side has a twice-seen position | 4,555 | 0.078 |

The timing covers replaying the recorded moves, maintaining the counts, checking claims and fivefold repetition, and comparing every answer to python-chess. The median is taken over five runs of each variant in rotating order. All three produced identical answers. The clock alone ruled out claims in 8,874 positions and fivefold in 9,579. The indexed version took about 1/21.5 of the direct replay time. The measured workload is the history and claim part of search. Runtime for solving an opening position remains unknown. [Replay benchmark](ClockClaimReplay.py) · [All timings](ClockClaimReplay.json) · [Separate query benchmark](ClockClaimCensus.py)

## Initial-position checks and reproduction

Both single-file candidates were run through the official local checker. Lint passed in both. The compiler reached the call evaluating the original target and exceeded the chosen budget of 85,000 Lean heartbeats. Separate evaluations of the indexed initial position for White and for Black also timed out. The research modules were checked with warnings treated as errors and with both implicit-parameter options disabled. The audit records the actual diagnostics, source hashes and axiom lists. No proof PR for the original problem was submitted. [Root audit](ClaimTimingRootCheck.json) · [Clock-filtered candidate](ClockFilteredOpeningAttempt.lean.txt) · [Indexed candidate](IndexedOpeningAttempt.lean.txt) · [Dependency order](ClaimTimingBuildOrder.txt)

For the empirical replay use python-chess 1.999 (chess 1.11.2) with the PGNs named by MasterHistoryIds.txt. Run ClockClaimReplay.py with the PGN directory and ID file as the two arguments. FindClaimableChecks.py takes the Tal archive as its argument. Both complete independently of the Lean proof.
