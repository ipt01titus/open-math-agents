# Two edge bounds for the remaining R(3,8) search

Research by @ipt01titus, 13 December 2026. Apache-2.0.

[Sharp.lean](Sharp.lean) proves the following implications in Lean 4.33.1, using the [degree-two theorem](../degree-two/kernel/) and the [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/273030).

| Theorem in Sixteen | Hypotheses still needed for classicalRamsey 3 8 = 28 |
| --- | --- |
| remaining_two | Middle and SmallCase |
| remaining_three | CatalogueCase, DenseCase and SmallCase |
| from_parent | The parent's H2 and SmallCase |

These are conditional proofs. The extension problems in the table remain open in this formalization. The [axiom reports](lean-check.txt) cover the implications, the structural lemmas and the individual graph certificates. There is no axiom asserting that the external enumeration is complete.

## What to search next

In a hypothetical triangle-free graph G on 28 vertices without an independent eight, the first root v has degree seven. Its 20 non-neighbours induce D with m between 42 and 49 edges. The choice of v forces regularity if m = 49. Choose a minimum-degree vertex y of D, breaking ties by maximizing the sum of the degrees of its neighbours. The graph K on the non-neighbours of y in D has no independent six. The number of edges in K is m minus that sum.

* [Middle](Min.lean) is the degree-three case. The 16-vertex graph K has at most 36 edges when m = 49. Otherwise 37 edges are allowed only if every degree-three vertex of D has a degree-three neighbour.
* [SmallCase](Sharp.lean) is the degree-four case with at most 30 edges on the remaining 15 vertices. No assumption about the completeness of the five-graph list below enters this bound.
* Both cases still require ruling out seven maximal independent rows of D with the stated coverage and column conditions. The individual graph counts do not measure how many row families remain.

| Order of K | Prior cap | New cap | Prior classes | Classes to allow |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 37 | 36 if m = 49, otherwise 37 | 2,228 | 1,594 if m = 49, up to 2,228 overall |
| 15 | 31 | 30 | 33,390 | 15,838 |

The counts come from the [external enumeration](../generate.log). The combined list of possible starting graphs drops from 35,618 to at most 18,066. This removes 17,552 graph classes, including many which might already fail before row selection.

[Sparse.lean](Sparse.lean) reuses the two shorter rooted searches from the [17-vertex classification](../degree-two/census/). A graph K of order 16 with minimum degree below four must belong to one of those two lists. [Cover.lean](Cover.lean) and [dispatch.py](dispatch.py) give kernel-checked relabellings to a list of 1,091 graphs, with explicit degree-sum checks for the 16 discarded entries. The other possibility in the proof is minimum degree exactly four. No claim of irredundancy of the list is needed.

## Why 37 edges cannot occur in the regular case

[Rectangle.lean](Rectangle.lean) uses the earlier codegree bound of four. Suppose two nonadjacent vertices have four common neighbours. Each has three private neighbours. If all nine cross edges between the two triples were present, each private neighbour would have three further neighbours outside the two closed neighbourhoods. Two vertices on the same side already have four common neighbours, so their further neighbours are disjoint. Across the two sides, disjointness follows from triangle-freeness. This would require 18 distinct vertices where only 16 are available.

[ThirtySix.lean](ThirtySix.lean) applies this argument to v and y. Every neighbour of y in D has degree at least four in D. Equality for all three would force all nine cross edges. Thus the sum removed is at least 13.

## Why the 31-edge layer can be omitted

[Boundary.lean](Boundary.lean) first handles m at most 48 by counting neighbours and using the nine-vertex Ramsey bound. In the remaining regular case we may assume Middle throughout, including after changing the first root. [Min.lean](Min.lean) then bounds the codegree in G by three. This use of the degree-three hypothesis is essential.

For a vertex x of degree four in D, let C(x) be its three neighbours among the seven neighbours of v. Adjacent vertices have disjoint columns. Two columns with a common neighbour in D meet in at most two indices. Three distinct columns share at most one index. These facts give the [path count](Layers.lean) inside the set A of degree-four vertices. In the 31-edge case every vertex of A has neighbour-degree sum at most 18. [Bands.lean](Bands.lean) shows that A has at least seven vertices and every vertex in it has exactly two neighbours in A. The other two have degree five.

[Matching.lean](Matching.lean) shows that every degree-six vertex has at most one degree-six neighbour. Write a, b, c for the counts of degrees four, five, six. The identities c + 2 = a and b + 2a = 22, together with 2a + 5c ≤ 5b, force (a,b,c) = (7,8,5). At least 39 of the 40 incidences at degree-five vertices go to other degree classes. An edge inside the degree-five class would use two incidences. Hence its eight vertices are independent, contradicting the absence of an independent seven. [EndCount.lean](EndCount.lean) proves this contradiction and [Instantiate.lean](Instantiate.lean) transfers the column conditions from G.

## Five individual exclusions

The optional [audit](audit.cpp) of the 6,974,064 previously generated graphs D found five with minimum degree four and 31 edges left in K. The first five records of [counts.txt](counts.txt) give their adjacency masks. The following histogram records minimum degree, m, edges of K, the least minimum degree of K among tied pivots, and frequency.

[Patterns.lean](Patterns.lean) and [five.py](five.py) prove an obstruction on each of those five labelled graphs, including arbitrary relabellings. Two have a cycle of length five on degree-four vertices. Disjoint consecutive columns of size three on seven indices are impossible around such a cycle. In the other three, two endpoints of a length-two path on degree-four vertices must share at least two row indices. The insertion tables cover every possible row containing both endpoints by 30 masks. Each of the 900 ordered pairs, including repetitions, misses a certified independent six. This yields the required violation with the two row indices. The audit supplies examples only. Proving that these five graphs exhaust the extremal layer would give a separate route to removing it in the parent's standalone H3.

## Reproduce

Follow the [degree-two instructions](../degree-two/kernel/README.md) through both earlier builds, with formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From that Lake project, set BOUNDARY to this directory's absolute path. Use a fresh output directory.

```sh
lake env python3 -B "$BOUNDARY/replay.py" "$PWD/two-contacts-build" "$PWD/degree-two-build" "$PWD/boundary-build" --jobs 2
```

The default of one job reduces memory use. The generated modules include Catalogue, All2, All3 and Examples. The script verifies the parent and degree-two input digests, compiles all modules and audits the reported axioms. Use `--generate-only` to inspect the generated Lean files. The proof uses kernel decisions. Neither the Python search nor the C++ census is trusted as a proof.

To reproduce the optional external histogram, run `python3 -B recount.py /path/to/cores.bin` in this directory. Omitting the argument rebuilds the earlier catalogue in a temporary directory. This requires Python 3.9+, a little-endian host and a C++17 compiler supporting GCC or Clang bit operations. The accepted input SHA-256 is `54fc6849e6dd8676bad9892669d2af9f6c430968ba2b5fef7a4c3fdf8dd7d83f`.
