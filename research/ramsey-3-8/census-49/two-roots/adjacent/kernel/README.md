# Ramsey R(3,8) in Lean — eliminating the 47-edge boundary and forcing six contacts

Research by @ipt01titus, 14 December 2026. Apache-2.0.

This directory continues the [36-edge analysis](../README.md). It contains a kernel proof of the 47-edge exclusion and a stronger choice of first root. **Two hypotheses are still open.** This is a research build for [the 28-vertex problem](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight), separate from any accepted solution.

## What a proof still needs

In a putative triangle-free graph G on 28 vertices with independence number at most seven, remove a vertex v of degree seven and its neighbours. The 20 remaining vertices induce D, with m edges and no independent seven. For each of the seven neighbours of v its contacts in D form an independent set. Enlarge these to maximal independent sets Mᵢ. A violation consists of indices J and an independent set S in D missed by all rows in J, with |J| + |S| ≥ 8.

Select a minimum-degree vertex y in D, maximizing the sum of its neighbours' degrees among ties. Let K be induced by its non-neighbours other than itself. The exact remaining hypotheses are [RootCount.Three and RootCount.Four](SparseRoot.lean). Both ask for a violation, subject to the column bounds and to **every row having size six if m ≥ 48**.

| Degree of y | Order of K | Remaining edges of K |
| --- | --- | --- |
| 3 | 16 | At most 35, plus 36 only when m = 48. In the latter case at most six vertices of D have degree three and their open neighbourhoods are pairwise disjoint. |
| 4 | 15 | At most 30. |

[FullRows.lean](FullRows.lean) proves both `RootCount.remaining : Three → Four → classicalRamsey 3 8 = 28` and `RootCount.step` with the same hypotheses and the exact conclusion of [step R3.H1](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight.R3.H1). The degree-two case uses the [earlier proof](../../degree-two/kernel/). The [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/273030) is an input. Its inclusion here does not imply upstream acceptance.

## The 47-edge exclusion

[Frontier.lean](Frontier.lean) proves `NextRoot.no47` independently of the two open hypotheses. Suppose m = 47, y has degree three and K has 36 edges. The choice of y bounds the neighbour-degree sum at every degree-three vertex by 11. [Profile.lean](Profile.lean) forces each such vertex to have one neighbour of degree three and two of degree four. Let x be the degree-three neighbour of y. Write X and Y for the other two neighbours of x and y respectively.

X lies in K and is independent. Each of its vertices has degree at most three in K. [PairDegree.lean](PairDegree.lean) forces both degrees to equal three. This rules out every X–Y edge. Transport K to the earlier certified list of 1,091 labelled representatives. [TestPair.lean](TestPair.lean) and the generated Scan module check all entries of the list. At degree sum 72 they require a witness for every nonadjacent degree-three pair. The generator found 55 ordinary triples and two exceptional triples.

Each witness is an independent triple T in K outside X with no edge to X. A vertex t of T of K-degree five cannot meet Y. Otherwise six neighbours of t together with x would give an independent seven. In the exceptional tests [Avoid.lean](Avoid.lean) verifies three independent fives. If b in Y met t, its other two contacts in K would miss at least one of the fives, which also avoids X and t. Adjoining x and b gives an independent seven. Thus X, Y and T together give an independent seven in all cases, a contradiction. [LinkPair.lean](LinkPair.lean) supplies the unlabelled argument.

The 37-edge exclusion uses [Adjacent.lean](Adjacent.lean). The regular case at 36 edges uses a change of root in [Split.lean](Split.lean). The equivalence in [Frontier.lean](Frontier.lean) records where this change of root uses the remaining extension hypothesis. The separate JavaScript calculation for m = 48 in the parent directory is still external.

## Why six contacts suffice at 48 edges

Put k = 98 − |E(G)| and d(u) = 7 − deg(u). Let f be the number of degree-seven vertices and let T be the sum, over all vertices, of the deficits of their neighbours, counted with multiplicity. Assume every degree-seven vertex leaves at least 48 edges. Other vertices leave at least 49 by the 21-vertex bound. Summing the edge counts of the non-neighbour graphs and using the sum of squared degrees gives the inequalities in [Deficit.lean](Deficit.lean):

- f ≥ 28 − 2k and f ≥ 2k.
- (k − 1)f ≤ T ≤ 12k when k ≥ 1.

Besides k ≤ 1 the only possibilities are (k,f,T) = (2,24,24) or (7,14,84). Equality forces all lower degrees to be six and those vertices to form an independent set. Fourteen such vertices are impossible. With four, every degree-seven vertex has exactly one neighbour of degree six. The six neighbours of any degree-six vertex together with two other degree-six vertices are independent. [EqualDebt.lean](EqualDebt.lean) excludes both cases.

[HighRoot.lean](HighRoot.lean) now finds a degree-seven root whose neighbours all have degree seven. To apply this to arbitrary rows, [SparseRoot.lean](SparseRoot.lean) first excludes m ≤ 47 under Three and Four. Hence every counterexample has at least 97 edges. [TotalRoot.lean](TotalRoot.lean) constructs a graph with exactly m + 7 + ∑ᵢ |Mᵢ| edges from any failed row test. At m = 48 even a single short row would leave at most 96 edges. This proves the transfer to the previous conditions without assuming that changing the root preserves the pivot.

## Testing pairs instead of all subsets on the 36-edge boundary

[PairRoute.lean](PairRoute.lean) gives an alternative sufficient condition. For a row R of size six, record the independent six-sets disjoint from R. A common entry in the records of two distinct row positions gives an independent eight. The two positions need not have different rows. A repeated row is feasible for the pair tests only if its record is empty.

The theorem `RootCount.sound_test` permits a superset of the candidate rows and a subset of the independent six-sets as witnesses. For the boundary, `RootCount.combine_tests` proves that `Below36` together with `Pair36 k` implies `Three`. The parameter k selects which vertices require column checks. At k = 3, a vertex of D-degree six, five or four may occur in at most one, two or three chosen rows respectively. The degree-three columns need no test in this formulation.

**External audit, not yet certified in Lean.** Run `node pairs.js` and compare with [pairs.json](pairs.json). [The program](pairs.js) uses the [previous generation procedure](../README.md) and checks its output graphs again. In the 3,775 classes it finds 616,357 possible rows of size six. For each pair of rows it intersects their bit sets of missed independent six-sets. The search tries nondecreasing row indices, retaining a duplicate only if the diagonal test succeeds. At each level it decrements the remaining column capacities for the row just chosen. A branch is pruned when a later row would exceed a capacity or fail a pair test.

| First condition excluding a seven-row family | Classes |
| --- | ---: |
| Pair tests alone | 3,721 |
| Additionally check vertices of degree six | 0 |
| Additionally check vertices of degree five | 13 |
| Additionally check vertices of degree four | 41 |

The 54 exceptional class indices are zero-based in generator order. In 24 classes one row can repeat under the pair test alone, and in two classes two rows can repeat. The independent all-subsets search restricted to size six visits 1,419,396 nodes, compared with 1,646,161 for the previous maximal-row search.

The data suggest targeting `Pair36 3`. A formal proof still has to cover all possible labelled cores up to relabelling, certify the list of six-sets, and verify the pair and capacity searches. Neither the class counts nor the output of JavaScript are premises of a Lean theorem here.

## Reproduction

Follow the [boundary instructions](../../boundary/README.md) through all three prior builds. Use Lean 4.33.1 in formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Set KERNEL47 to this directory's absolute path. Run from that Lake project with a fresh output directory.

```sh
lake env python3 -B "$KERNEL47/replay.py" "$PWD/two-contacts-build" "$PWD/degree-two-build" "$PWD/boundary-build" "$PWD/degree-three-build"
diff -u "$KERNEL47/lean-check.txt" "$PWD/degree-three-build/lean-check.txt"
```

[replay.py](replay.py) checks the prerequisite source digests, generates PairHints and Scan, compiles 31 modules and audits the axiom reports. The [recorded audit](lean-check.txt) covers 45 declarations. [scan.py](scan.py) proposes data and builds a tree of kernel decisions. The proofs use neither native evaluation nor a trusted answer from Python. Use distinct module names across build directories. In particular, the earlier build already contains a module named Hints.
