# Ramsey R(3,8) in Lean · the clean-root argument and 48 witnesses

Research by @ipt01titus, 15 December 2026. Apache-2.0. This continues the [previous proof](../README.md) for [Left to Solve](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight). The classical equality is due to McKay and Zhang (1992).

**Two finite coverage statements remain to be proved in Lean.** The kernel proves in [Result28.lean](Result28.lean) that they imply both the exact equality and the project's step R3.H1. The census and the enumeration of row families are external calculations. This directory is a research build.

## What changed

[Cut36.lean](Cut36.lean) removes the entire 36-edge case from the previous reduction. It proves that [Below36](../PairRoute.lean) and [Four](../SparseRoot.lean) suffice. In particular there is no need to prove a classification of the 3,775 classes from the previous experiment. That count is not used in the argument.

[Windows28.lean](Windows28.lean) and [Witness28.lean](Witness28.lean) then reduce both cases to the same search. Its only remaining hypotheses are `CleanRoot.Cover table 3 35` and `CleanRoot.Cover table 4 30`. A cover requires every family satisfying the hypotheses below to occur in an explicit table up to relabelling. The embeddings may rename the vertices and the rows independently. All 48 entries of [the table](Table28.lean) are ruled out by kernel proofs, including all their relabellings.

| Pivot degree | Vertices in K | Upper bound on edges in K | Families in the table |
| --- | ---: | ---: | ---: |
| 3 | 16 | 35 | 47 |
| 4 | 15 | 30 | 1 |

Let D be a triangle-free graph on 20 vertices without an independent seven, with 42 to 49 edges. Choose a minimum-degree pivot y, maximizing the sum of its neighbours' degrees among ties. Its non-neighbours other than y induce K. The seven rows Mᵢ are maximal independent sets of D. The two covers retain the following tests.

- Every vertex x occurs at least once and at most 7 − deg(x) times.
- Each row has at least four vertices, exactly six when D has at least 48 edges. For x outside a row, at least two of its vertices lie outside the neighbourhood of x.
- For distinct indices i and j, Mᵢ has at least three vertices outside Mⱼ and the union has at least eight vertices.
- The complement of each union of two distinct rows contains no independent six in D.

The last test is necessary because two row vertices and an independent six missed by both would give an independent eight in the original graph. [Distance.lean](Distance.lean) derives two neighbourhood inequalities by applying the previous degree-two theorem and the order-18 Ramsey bound. [RowDistance.lean](RowDistance.lean) transfers them to the assembled graph. A row of size three would be disjoint from all six other rows, already a contradiction. This proves the search restrictions for any putative counterexample.

## Why the first root can change

A clean vertex has degree seven and all its neighbours have degree seven. Removing it and its neighbours leaves a graph D with 49 fewer edges. A failed 36-edge case in the previous reduction would have 48 edges in D and seven rows of size six. Reassembling the graph gives 48 + 42 + 7 = 97 edges.

Suppose the two smaller cases Below36 and Four hold. For a clean root v and any degree-three vertex y of D, [Budget.lean](Budget.lean) bounds the sum of the three neighbour degrees in D by 12 at 97 edges and by 13 at 98 edges. Otherwise the pivot maximizing this sum leaves at most 35 edges and Below36 gives a contradiction. [PivotExists.lean](PivotExists.lean) handles the alternative where every degree is at least four using Four and the previous 49-edge analysis.

- At 98 edges every vertex has degree seven. [NoRegular.lean](NoRegular.lean) uses the weight bound to show that between the two private triples of a pair sharing four neighbours there is exactly one missing edge. The earlier change-of-root argument rules this out. The resulting bound of three common neighbours also removes the exceptional case in the degree-four argument.
- At 97 edges there are two units of degree deficit. Call their locations u and w, allowing equality. Vertices outside their closed neighbourhoods are clean. For each such x, [Lost.lean](Lost.lean) forces at least four walks of length two from x to the two units together, counting multiplicity. [WalkBound.lean](WalkBound.lean) bounds the total at each unit by 30. Hence there are at most 15 outside vertices. This excludes coincident and adjacent locations and leaves at most one common neighbour.
- With one common neighbour, the two walk bounds are tight. Its five outside neighbours are independent. Deleting these five leaves ten vertices spanning five edges. If these edges fail to form a matching there is an independent six. If they form a matching, triangle-freeness allows an eleventh vertex and one non-neighbour from each matched pair. Either way adding u and w gives eight. See [Shared.lean](Shared.lean) and [TenEdges.lean](TenEdges.lean).
- With no common neighbour, [FillPair.lean](FillPair.lean) adds the edge uw without creating a triangle or increasing the independence number. This would produce the excluded regular case.

## External check and kernel certificates

[window.cpp](window.cpp) reads the [original census](../../../../README.md), applies the pivot bounds and searches for unordered families of seven rows. It enumerates maximal independent sets by pivoting on the complement, then branches on a vertex still uncovered. Among the remaining rows containing the vertex, the earliest one chosen determines the branch. Rows missing the vertex remain available in that branch. Distinct indices cannot repeat a row by the private-neighbour inequality. An exact memoized independence computation checks each row pair.

| Edges in D | Input classes | Classes after pivot tests | Families after pair tests | Families after triple tests | Families after quadruple tests |
| --- | ---: | ---: | ---: | ---: | ---: |
| 44 | 15 | 15 | 0 | 0 | 0 |
| 45 | 479 | 479 | 0 | 0 | 0 |
| 46 | 10,119 | 10,117 | 0 | 0 | 0 |
| 47 | 132,965 | 132,911 | 0 | 0 | 0 |
| 48 | 1,090,842 | 1,086,355 | 20 | 0 | 0 |
| 49 | 5,739,644 | 5,602,987 | 28 | 1 | 0 |
| Total | 6,974,064 | 6,832,864 | 48 | 1 | 0 |

The original census gives no classes at 42 or 43 edges. Family counts use the fixed labelling of each representative, with row order ignored. [window.txt](window.txt) gives the edge count followed by 16 counters indexed from zero. Counters 0–6 count nodes at each depth. Counter 7 counts complete families. Counters 9, 11, 13 and 15 count those surviving tests through triples, quadruples, quintuples and all subsets, respectively. Counters 8, 10, 12 and 14 add a diagnostic check on every nonadjacent pair in the assembled graph to the preceding odd counter. That diagnostic is never used for pruning.

[exceptions.txt](exceptions.txt) gives 20 adjacency masks and seven row masks per record. Bit zero denotes vertex zero. [certificates.py](certificates.py) independently enumerates every independent set in each recorded graph, verifies the search conditions and finds an independent eight. [witnesses.txt](witnesses.txt) lists the zero-based record, edge count, pivot degree, edges of K, number of rows used, row indices and vertex indices. Entry 18 is the only one requiring four rows. Vertices 2, 4, 14 and 15 are independent and are missed by rows 0, 2, 3 and 4.

Each Lean certificate checks the cardinalities, every required nonedge and every required absence from a row using kernel reduction. The transfer lemma proves that these facts persist under the two embeddings. Neither the C++ search nor Python is imported as evidence for coverage. The remaining work is to certify the enumeration of D and of the row families passing the pair tests, or to prove the two covers by a different argument.

## Reproduction

Follow [the previous instructions](../README.md) through the four earlier builds in formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. Set CLEAN to the absolute path of this directory. Use a fresh output directory from the Lake project.

```sh
lake env python3 -B "$CLEAN/replay.py" "$PWD/two-contacts-build" "$PWD/degree-two-build" "$PWD/boundary-build" "$PWD/degree-three-build" "$PWD/clean-build"
diff -u "$CLEAN/lean-check.txt" "$PWD/clean-build/lean-check.txt"
```

[replay.py](replay.py) rebuilds 22 modules and checks [the axiom reports](lean-check.txt). The external computation is optional. To repeat only the independent witness check and reproduce Table28.lean, run the first command. To regenerate the original catalogue and repeat the search on a little-endian host, run the second. An existing cores.bin can instead be supplied with `--cores /path/to/cores.bin`. The script checks its SHA-256 digest before use.

```sh
python3 -B "$CLEAN/verify.py" --witnesses-only
python3 -B "$CLEAN/verify.py" --jobs 6
```
