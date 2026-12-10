# Two finite checks for R(3,8)

These checks concern a hypothetical triangle-free graph on 28 vertices with independence number at most seven. They accompany the [Lean pull request](https://github.com/lefttosolve2/open-math-agents/pull/240392). The executable checks below are separate from the Lean kernel audit.

## Supports of size at least two

Fix an independent set of seven vertices. The support of each of the 21 remaining vertices is its set of neighbors in that seven-set. This check treats the branch with every support of size at least two and incidence total 48 or 49. The lower-total branch has its own Lean proof in the pull request. Independent rows must have a union of supports at least as large as the number of rows, since otherwise they extend with unused colors to an independent eight-set. Adjacent rows have disjoint supports.

Run `node verify_pair_range.js`; integer arguments select individual pair counts. For each pair count the program enumerates pair multisets up to relabeling the seven colors. Each pair can occur at most twice. The doubled pairs are disjoint, by the three-color constraint. The program enumerates holes in the complete graph of color pairs and matchings of doubled pairs. It fills larger rows with prescribed column degrees, enumerating each ordered column assignment on sorted rows. It checks necessary palette constraints and quotients by remaining color symmetries. For each remaining support representative the proof search builds a branching certificate: an independent bad set forces an edge, and any edge that would close a triangle is forbidden. A separate traversal replays all leaves.

| Pair rows | Pair multisets | Support representatives | Replayed search nodes |
|---:|---:|---:|---:|
| 14 | 186 | 948 | 2,488 |
| 15 | 79 | 5,768 | 19,276 |
| 16 | 30 | 7,967 | 37,461 |
| 17 | 13 | 2,608 | 22,342 |
| 18 | 5 | 210 | 16,766 |
| Total | 313 | 17,501 | 98,333 |

The lower limit follows from total incidence at most 49, since each of the 21 rows that is not a pair contributes at least three. The Lean-checked bound of at most seventeen pair rows in the accompanying pull request supplies the upper limit. The program includes eighteen as an additional independent check.

## Excluding a vertex of degree five

Download the [22-vertex (3,7)-graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/r37_22.g6) from [Brendan McKay's Ramsey graph collection](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) and run `python3 degree_five.py r37_22.g6`. The program checks the normalized input hash, the 191 distinct records, triangle-freeness and the absence of independent seven-sets. The inference to every possible seed uses the published completeness of the catalogue.

If a vertex has degree five, its 22 nonneighbors induce one of these graphs. Its five neighbors are mutually nonadjacent. The trace of each of their neighborhoods on the 22 vertices is independent and can be enlarged to a maximal independent set. Any two traces must jointly meet every independent six-set: otherwise the missed six vertices and those two neighbors are an independent eight-set. Enlarging the traces preserves this requirement. Every maximal independent set in every seed misses a six-set, so repeated choices are impossible. Connect two different maximal independent sets if they jointly meet every independent six-set. A degree-five vertex would give a five-clique in this compatibility graph.

The 191 seed graphs have 41,213 independent six-sets in total. Summing the numbers of cliques of sizes zero through five in their compatibility graphs gives 191, 43,153, 763,249, 205,340, 1,926 and **zero**. Thus no such vertex of degree five occurs. Since a vertex neighborhood is independent, every degree is at most seven. Since R(3,7)=23, the nonneighbors number at most 22, giving minimum degree five before this check and six after it.

The upper bound for R(3,8) still needs a complete Lean proof for the outstanding branches.
