# The 36-edge layer in the two-root search for R(3,8)

Research by @ipt01titus, 13 December 2026. Apache-2.0.

This note continues the [previous bounds](../boundary/). It gives a structural proof for the regular branch and an independent finite check for the two remaining values of the core edge count. It is **partial progress** on the Lean formalization of [the exact equality](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight). The JavaScript calculations below do not enter the Lean kernel.

## Precise scope

Use the first root, second root and row conditions from [the parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/273030). In a putative triangle-free graph on 28 vertices with no independent eight, the chosen degree-seven vertex has 20 non-neighbours inducing a graph D with independence number at most six and m between 42 and 49 edges. The choice ensures regularity of the original graph when m = 49. Write w(a) for the sum of the D-degrees of the neighbours of a. Choose a minimum-degree vertex y of D maximizing w on that class. Its non-neighbours in D induce K. By triangle-freeness the edge count of K is m − w(y).

This work concerns degree three at y, so K has 16 vertices and independence number at most five. For degree two see the [completed case](../degree-two/kernel/). For degree four the previous 15-vertex bound of 30 still applies.

| m | Why an upper-bound proof may restrict K to at most 35 edges |
| --- | --- |
| 42–46 | The distance argument below gives w(y) ≥ 11 whenever K has at least 36 edges. |
| 47 | A second adjacent degree-three vertex gives two independent private pairs. A small enumeration excludes them. |
| 48 | A new generation from the empty graph and a seven-row test exclude the 36-edge layer. |
| 49 | Reroot the original graph. Some degree-three pivot leaves at most 35 edges whenever this branch is needed. |

The regular result is existential in the root. It does not bound the number of edges left by every arbitrary choice of root. The 47 and 48 entries rely on external computation. The resulting list of possible starting classes has 791 graphs of order 16, by the [earlier count](../generate.log). This is a count of seeds before the extension tests. A Lean proof still needs the extension cases, including the two external calculations.

## A local distance restriction for m at most 48

Assume K has at least 36 edges. For every degree-three vertex a of D, its corresponding graph K(a) has at least 36 edges by the tie rule, and w(a) ≤ 12. If two distinct degree-three vertices a and b shared a neighbour z, they would be nonadjacent. Then b would have degree at most two in K(a). The non-neighbours of b inside K(a) have independence number at most four and hence number at most 13 by R(3,5) = 14. There are exactly 13 of them, with maximum degree at most four, so they induce at most 26 edges. Deleting b and its neighbours therefore removes at least ten edges of K(a). This is precisely the sum of the degrees of its neighbours there. In D the additional neighbour z has degree at least three. Consequently w(b) ≥ 13, a contradiction.

Thus the open neighbourhoods of all degree-three vertices are disjoint and there are at most six such vertices. Each has at most one degree-three neighbour, giving weight at least 3 + 4 + 4 = 11. In particular 36 edges in K require m at least 47. At m = 47 every degree-three vertex must have a degree-three neighbour and two degree-four neighbours.

## Excluding 37 edges even when m = 48

If K has 37 edges, its minimum degree is at least three. Indeed a vertex of degree at most two would leave the 13-vertex graph above and remove at most ten edges since K has maximum degree five. Now w(y) ≤ 11, so y has a degree-three neighbour x. Write X for the two other neighbours of x and Y for the two other neighbours of y. Both vertices of X belong to K, hence have degree at least four in D. As w(x) ≤ 11 both have degree exactly four in D and degree three in K. In particular X and Y have no edges between them.

At least twelve vertices of K have degree five. Otherwise summing degrees with the two degrees of three and all other degrees at most four or five gives at most 73. At most six of those twelve touch X. Each remaining vertex t already has five neighbours in K and cannot acquire any in Y. Otherwise its D-neighbourhood together with x would be an independent seven. Thus there are at least six vertices avoiding X and Y. Three are independent by R(3,3) = 6, and adjoining X and Y gives seven, a contradiction.

## Rerooting at m = 49

In a 7-regular counterexample every nonadjacent pair has at most four common neighbours. For the earlier argument see [the codegree proof](../degree-two/kernel/Codegree.lean). It uses the 17-vertex, 40-edge lower bound for triangle-free graphs without an independent six. Each pair with four common neighbours has two private triples. They cannot have all nine cross edges, by the [rectangle argument](../boundary/Rectangle.lean).

Fix such a pair v,w. Let r be the number of cross edges. Rooting at v makes w a vertex of minimum degree three in the 20-vertex core. Its weight is 21 − r, so its 16-vertex remainder has 28 + r edges. Maximizing weight among degree-three vertices can only reduce this count. If r ≤ 7 we are done. Suppose every such pair has exactly eight cross edges.

Let p,q,s be the three private neighbours of v and let t be the unique private neighbour of w not adjacent to s. Let L consist of v and the two other private neighbours of w. All three vertices p,q,s are adjacent to all of L. The sets
A = N(p) ∖ N(q), B = N(q) ∖ N(p) and U = N(s) ∖ L
have sizes three, three and four, respectively. In fact p and q share L and t, hence exactly four neighbours. There is one missing edge between A and B. All vertices in A, B and U lie outside L and avoid L, by triangle-freeness. Thus their union has independence number at most four.

First suppose a lies in A and U. Then s and p share L and a, and their private triples have exactly one missing cross edge. At least two private neighbours of s are therefore adjacent to all private neighbours of p, including t. These two vertices lie in U and outside B, since B lies in N(q) and q is adjacent to t. Among A except a there is a vertex adjacent to all of B, and this vertex is private to p against s. Both chosen vertices must avoid all of B by triangle-freeness. They and B form an independent five. This is impossible, and by symmetry U also misses B.

Now choose the two vertices of A adjacent to all of B. At least two vertices of U must have a neighbour among those two, or three vertices of U together with those two give an independent five. Each of the two vertices of U with such a neighbour avoids B by triangle-freeness. Again they and B form an independent five. This proves the required existence of a better root.

The same argument applies to the standalone extension case when m = 49. If the seven rows obey all subset tests, construct a graph by adding seven mutually nonadjacent row vertices and a new root adjacent precisely to them. Join each row vertex to its row in D. Each row has size six and the sum of the column capacities is 7·20 − 2·49 = 42, so all columns are tight. The graph is 7-regular. It is triangle-free by row independence. An independent eight would contradict either a subset test or the bound on the independence number of D. This justifies rerooting even when starting from a candidate family of rows.

## Independent finite check for m = 47

Let x be the degree-three neighbour of y, and use X and Y as above. Now both members of X have D-degree four, giving K-degree at most three. If one had K-degree at most two, it would leave 13 vertices with independence number at most four. These have minimum degree four by R(3,4) = 9. The other member of X is among those 13, a contradiction. Thus both have K-degree three, there are no edges between X and Y, and K has minimum degree three. For the latter assertion, a degree-two vertex would have to be adjacent to both members of X by the same 13-vertex argument. Removing that degree-two vertex and its neighbours then removes only six edges, whereas at least ten must be removed.

Root K at one member of X. Its 12 non-neighbours have independence number at most four and at least 21 edges, since the root's three neighbours have degree at most five each. There are 11 such 12-vertex bases. Keeping all the rooted extensions and choices of the other member of X yields 266 records. These counts allow repetitions under isomorphism.

Call the vertices of K outside X and avoiding X the available vertices. Three independent available vertices avoiding Y would finish the proof by adjoining X and Y. For 260 records we can choose three of K-degree five, which must avoid Y by the argument with x above.

For the other six records, each b in Y must have a stable triple of contacts in K outside X, since its D-degree is four. These contacts must meet every independent five of K outside X. Otherwise that five together with x and b is an independent seven. The checker takes the union of all triples passing this test. In each record three independent available vertices remain outside the union. This excludes the last records without enumerating any rows of the original 28-vertex graph.

## Independent finite check for m = 48

Here the sum of the three contact sizes from the neighbours of y into K is nine. Each size lies between two and five. The multiset (2,2,5) is impossible because two degree-three neighbours of y would share y. The two patterns to test are (2,3,4) and (3,3,3). The program generates all 803 possible 36-edge K up to isomorphism. It obtains 4,147 rooted constructions, representing 3,775 distinct graphs D.

The final search checks whether seven maximal independent sets of D, with repetitions allowed, can serve as rows. For every choice of k row positions the vertices outside those rows must have independence number at most 7 − k. A larger independent set together with those row vertices would have size at least eight. The condition is preserved when a row is enlarged. For k = 7 every vertex must be covered. The search branches on a vertex not yet covered and selects the earliest available row covering it. Subsequent choices discard earlier rows covering the pivot, keeping all rows missing it. Rows may be repeated. Thus an admissible multiset always has a branch. At each extension the program tests all newly formed subsets of positions using the exact recurrence for independence number, splitting on the inclusion of one vertex.

| Chosen rows | Search nodes |
| ---: | ---: |
| 0 | 3,775 |
| 1 | 133,946 |
| 2 | 883,277 |
| 3 | 599,870 |
| 4 | 25,267 |
| 5 | 26 |
| 6 | 0 |
| 7 | 0 |

## Completeness of the finite generation

The first stage adds vertices in all possible ways to the empty graph, keeping triangle-free graphs of independence number at most three through order eight. Such a graph can always be obtained by deleting and adding back its last vertex. An added vertex must be attached to an independent set meeting every independent triple already present. Isomorphism pruning only discards a graph after finding an adjacency-preserving bijection. Vertex colours accelerate the test.

For orders n = 11, 12, 13 with independence number at most four, the possible minimum degrees range from n − 9 to four, by R(3,4) = 9. Removing a minimum-degree vertex and its neighbours leaves one of the small graphs. At order 16 with 36 edges and independence number at most five the minimum degree d lies between two and four, by R(3,5) = 14 and the degree sum. Its 15 − d non-neighbours have at least 36 − 5d edges. The order-16 seeds by minimum degree are 5, 365 and 433. In particular, the input to this calculation does not depend on the prior catalogue of 20-vertex graphs.

In each reconstruction the neighbours of the new root are independent. Their contacts in the base graph are independent too. All sorted lists of contact sets are considered, including repetitions. For every nonempty subset of k new neighbours, the union of the corresponding contact sets must meet every independent set of size one more than the allowed independence number minus k. This checks the independence constraint for sets missing the root. Sets containing the root are controlled by the preceding stage. Degree and edge bounds are enforced in the construction. In the 48-edge check, a degree-two vertex of K must gain at least two neighbours in D. Gaining only one would give a degree-three vertex sharing a neighbour with y. All degree-three vertices are tested against the maximal weight of 12.

## Replay and status

Run `node verify.js` from this directory and compare the two JSON lines to [the recorded output](verify.log). The script is self-contained and uses only 20-bit masks. The arithmetic and set enumeration are ordinary JavaScript. No prior census files are read. The [earlier full external computation](../../README.md) is a separate, larger search.

The official local checker accepted a reduction of the degree-three extension step to a 36-edge bound, sharpened to 35 at m = 49, and a 17-vertex density lemma. It separately accepted a proof of the density lemma adapted from [Deldor14's earlier work](https://github.com/lefttosolve2/open-math-agents/pull/5749). The two local draft file SHA-256 values, in that order, were

- `752812bc3135f231e49ea040a472c7e701c97d6fa70712c6a2e937a745d56cfb`
- `f0be2a3950a12c4a6d68f4fb067dfd132b00149d0682644cdfefac9df701e909`

These are local check results. Their prerequisite is the [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/273030). Neither dependent draft is submitted here. The separate local Lean lemmas `NextRoot.no_sharing` and `NextRoot.boundary` prove the distance and degree restrictions above. A large Lean kernel evaluation for the 47-edge catalogue was interrupted because of memory use. A future formalization could use explicitly bounded chunks of the 266 rooted tests. This research directory contains the mathematical argument and an executable finite check. It makes no claim that the two finite computations have passed Lean.
