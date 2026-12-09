# At most seventeen pair rows at total incidence 48 or 49

Consider the 21 outside vertices of a putative triangle-free 28-vertex counterexample relative to an independent seven-set. Write the neighborhood of each outside vertex inside the seven-set as its support. We work in the branch in which every support has size at least two. The outer graph has these necessary properties.

* Adjacent vertices have disjoint supports.
* For every independent set of outside vertices, the size of the union of their supports is at least their number. Otherwise they can be enlarged to an independent eight-set.
* Each of the seven colors occurs at most seven times. Its neighbors are independent, since the original graph is triangle-free. At total incidence 49 each occurs seven times. At total 48 one occurs six times and the other six occur seven times.

Call an outside vertex with support of size two a pair row, and let p be the number of pair rows. In any four-color set containing k supports, at least k − 4 edges occur, since deleting one endpoint of every edge leaves an independent set. Every such edge joins disjoint pairs. The union of those two pairs determines the four-color set uniquely. Each pair support is contained in ten four-color sets. The pair-to-pair degree sum is therefore at least 20p − 280. Every pair row has degree at most five: its neighbors are independent and their supports use at most the five remaining colors. Thus 20p − 280 ≤ 5p, giving p ≤ 18.

## Eighteen pair rows

A repeated pair has multiplicity at most two by the independent-set condition. In three colors, all pair supports intersect, so their rows form an independent set of size at most three. In any five colors there are at most ten pair rows. Indeed, this follows from the ten possible pairs when they are all distinct. If a pair is doubled, the three other colors permit at most three connecting pairs in total, and at most three pairs lie wholly on those other colors. This gives at most eight rows. Applying the same argument on all seven colors, a doubled pair permits at most 2 + 5 + 10 = 17 rows. At p = 18 all pairs are therefore distinct. The missing three edges of the complete graph on the seven colors specify the pair rows.

The accompanying script generates each of the 1,330 three-edge deletions up to permutation of the seven colors. For each of the five representatives, and each possible choice of the deficient color (including no deficient color), it fills in the three remaining rows column by column. Each column is assigned all subsets of those three rows with the required column count. Requiring each row to have at least three colors, sorting the three rows, and quotienting by permutations preserving the missing edges yields the following counts.

| Missing-edge shape | Sorted completions | Inequivalent completions |
|---|---:|---:|
| Three-edge star | 88 | 11 |
| Triangle | 133 | 13 |
| Three-edge path | 315 | 58 |
| Two-edge path and disjoint edge | 756 | 184 |
| Three disjoint edges | 1,810 | 85 |
| **Total** | **3,102** | **351** |

For each of the 351 representatives, a search finds a set of rows that would violate the independent-set condition if it contained no edge. It branches on all possible choices of its first edge. Edges joining intersecting supports, edges making a triangle, and edges excluded by an earlier sibling are unavailable. The separate replay computes these conditions again directly from sets of edges and checks every branch and leaf. The 351 replayed certificates contain 18,886 nodes; the largest has 698. The branch order affects the node count.

Run `node verify_eighteen_pairs.js` in this directory. The file is self-contained. This establishes the exclusion by reproducible finite computation. Individual graph certificates were also checked in Lean, but the single Left to Solve check joining all cases had no confirmed final verdict when the local environment disconnected.

## A further reduction at seventeen pairs

The separate Lean theorem in `TripleFive.lean` excludes seventeen pair rows with three triple supports and one quintuple. Its mathematical proof is in `TripleFive.md`. Combining those two results with the previous maximum support size of five leaves the following possible profiles of the rows larger than two. A digit gives one row size. A listed profile is a remaining case, not an existence claim.

| Total incidences | Remaining profiles |
|---|---|
| 48 | 3344, 33334, 333333 |
| 49 | 3345, 3444, 33335, 33344, 333334, 3333333 |

For the short profile count, write a, b, c for the numbers of rows of sizes three, four and five. Then a + 2b + 3c is six or seven, respectively; a + b + c is at least four; and (3,0,1) is excluded. The minimum-support-one branch and completeness in Lean for the other support histograms remain open.
