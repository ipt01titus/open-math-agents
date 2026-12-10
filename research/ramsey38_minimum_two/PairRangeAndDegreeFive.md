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

## Necessary conditions used by the support enumerator

For a set of at most three colors, the rows supported on that set are mutually nonadjacent, since two supports of size at least two intersect. If more rows than colors occurred there, the rows and the unused vertices of the independent seven-set would contradict the independence bound. In particular a pair occurs at most twice and doubled pairs form a matching.

Fix four colors. A row supported there can be adjacent to another such row only when the two supports are complementary pairs. For each of the three splittings into two pairs, one can hit every possible edge by taking all rows of the less frequent pair. The independence bound therefore limits the number of rows on the four colors to four plus the sum of these three smaller multiplicities. There must also be at least one distinct edge per row in excess of four: deleting one endpoint from each edge leaves an independent set. An edge counted in this way has a unique four-color union. Each pair row has at most five neighbors among the 21 rows, as its other two neighbors already lie in the seven-set. Twice the total positive excess across the four-palettes is thus at most five times the number of pair rows. This proves the two filters used before certificate generation.

The upper incidence total 49 comes from seven colors of degree at most seven. At weight 49 all seven column degrees are seven. At weight 48 exactly one is six. The Lean profile theorem bounds every row size by five in this branch. There are at most seven non-pair rows, so the seven-bit base-128 canonical keys in the verifier fit exactly in a JavaScript integer.

The degree-five calculation reproduces the first minimum-degree split in [McKay and Zhang (1992)](https://users.cecs.anu.edu.au/~bdm/papers/McKayRamsey_R38.pdf) using the pairwise six-set condition. [Radziszowski and Kreher](https://repository.rit.edu/article/640/) give the completeness of the 191 seeds. For degrees six and seven there are additional seed classes.

The kernel-checked file `NeighborhoodSeed.lean` derives the pairwise hitting condition for every vertex of any hypothetical graph on 28 vertices. Instantiating it at degree five gives precisely the condition checked above on 22-vertex seeds.

## Seeds that extend to 22 vertices

A minimum-degree-six vertex leaves 21 nonneighbors. Each of its six neighbors has at least five neighbors among those 21: it is adjacent to the chosen vertex and to none of the other five neighbors. Enlarge each trace independently to a maximal independent set of the seed, retaining the lower bound of five elements. The enlarged traces must satisfy a condition for every nonempty choice of k traces. Their union must meet every independent set of size 8-k in the seed. Otherwise the k neighbors with that independent set give eight independent vertices in the original graph. This condition is monotone under enlargement. A trace can be repeated and the verifier explicitly allows repetitions.

Applying this test to each of the 22 vertex deletions from each of the 191 catalogue parents excludes all 4,202 parent/deleted-vertex choices in 57,869,767 search nodes. A fast dynamic program tests independence on the vertices avoided by any selected traces. All counts in this section retain labelled deletions, including isomorphic seeds.

If the minimum degree is seven, the whole graph is seven-regular, since no degree exceeds seven. Deleting a vertex and its seven neighbors leaves 20 vertices. Each of its seven neighbors has exactly six neighbors in the seed. The 20 seed vertices have total degree 140 in the original graph, of which 42 are edges to the seven neighbors. Thus the seed has 49 edges. At each seed vertex x a feasible family of seven independent six-sets must cover x exactly 7 minus its seed degree times.

Of the 44,121 parent/deleted-pair choices, 374 leave precisely 49 seed edges. A search through 58,373,698 nodes found no family satisfying both the pairwise six-set condition and the exact coverage counts. The two counts are necessary even before testing the additional conditions on three or more traces.

Together the three minimum-degree computations give the following restriction: choose a vertex of minimum degree in a hypothetical counterexample. Its nonneighbor subgraph cannot be an induced subgraph of any of the 191 catalogue graphs on 22 vertices. For degrees six and seven, this result covers only seeds that admit such an embedding. Other seeds still require a separate argument. The finite enumerations use JavaScript outside the Lean kernel.

Run `node verify_catalogue_deletions.js r37_22.g6` to reproduce both deletion checks. The optional final argument `six` or `seven` selects one computation.
