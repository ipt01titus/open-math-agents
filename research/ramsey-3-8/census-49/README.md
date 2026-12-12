# Ramsey R(3,8) via the non-neighbours of one vertex

This directory contains a reproducible computation for all four hypotheses of the
[Lean reduction R2](https://github.com/ipt01titus/open-math-agents/blob/91d4f933ba9cf85e2aa84778e923efdb78b8333d/reductions/RamseyNumbers.ramsey_number_three_eight.R2.lean) of
[RamseyNumbers.ramsey_number_three_eight](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight).
The local project checker accepted the implication from those hypotheses to the exact equality.
The hypotheses themselves still need Lean proofs. The external computation below supplies evidence
for each one and does not enter the Lean kernel.

## Result

Every representative is a triangle-free graph on 20 vertices with independence number at most six.
Representatives are counted up to isomorphism. The search looked for a family of seven maximal
independent sets satisfying the constraints below. Equal rows were allowed.

| Edges | Representatives | Reached seven rows | Rechecked by second solver |
| ---: | ---: | ---: | ---: |
| 42–43 | 0 | 0 | 0 |
| 44 | 15 | 0 | 15 |
| 45 | 479 | 0 | 160 |
| 46 | 10,119 | 0 | 159 |
| 47 | 132,965 | 0 | 167 |
| 48 | 1,090,842 | 0 | 156 |
| 49 | 5,739,644 | 0 | 160 |
| **Total** | **6,974,064** | **0** | **817** |

The 44–48 counts agree with the 20-vertex column of Table 12 in
[Goedgebeur and Radziszowski](https://arxiv.org/abs/1210.5826). Their table gives a question mark
for 49 there. No external graph catalogue is needed for this experiment. The Ramsey equality itself
was proved by McKay and Zhang in 1992. This work concerns its formalization.

## Reproduce from the empty graph

Run `python3 replay.py --jobs 8` from this directory. Use Python 3.9 or later and a C++17
compiler with GCC or Clang bit operations on a little-endian 64-bit machine. Set `CXX` to
a compiler executable if needed. Allow roughly 1 GB of RAM and 250 MB of temporary disk space.
The script builds in a temporary directory, checks the intermediate counts, compares the full
catalogue digest and the two search logs, and removes intermediates on exit. The extension search
took about eight minutes on the original ten-thread run. Timing depends on hardware.

- [generate.log](generate.log) lists raw construction counts before deduplication, class counts and edge histograms.
- [extensions.log](extensions.log) lists the edge count and search nodes at depths 0 through 7. Depth 0 counts input graphs.
- [audit.log](audit.log) lists the edge count, valid input graphs, second-solver sample and successful extensions in that sample.
- [lean.log](lean.log) records the local project check and three separate `#print axioms` queries. The Python script checks the numerical experiment only.

The catalogue has 167,377,536 bytes. Each record is three little-endian 64-bit words.
Bit `i*(i-1)/2+j` for `j<i` encodes the edge between zero-based vertices i and j, starting
at the low bit of word zero. Records are ordered lexicographically by unsigned words.
The SHA-256 digest is `54fc6849e6dd8676bad9892669d2af9f6c430968ba2b5fef7a4c3fdf8dd7d83f`.

## Why 20 vertices and at most 49 edges suffice

Suppose a triangle-free graph on 28 vertices has no independent eight. Each degree is at most seven.
Write d(v) for the degree and e(v) for the number of edges induced by the non-neighbours other
than v. The degree-sum identity and triangle-freeness give

$$
\sum_v \left(e(v)+d(v)^2-14d(v)\right)=0.
$$

Those non-neighbours have no independent seven, since v could be added. If d(v) is at most
six, there are at least 21 non-neighbours. The Lean density lemma gives at least 49 edges on
any 21 of them, so the summand is positive. Consequently a graph with any degree below seven
has a degree-seven vertex with e(v) at most 48. If every degree is seven, there are 98 edges
and the seven neighbours together account for exactly 49 edges, leaving 49.
In either case a suitable vertex leaves a 20-vertex graph D with at least 42 edges by the same
density lemma. These arguments and a lower-bound witness on 27 vertices are in the Lean file.

The seven neighbours of v form an independent set. Their respective neighbours in D form
independent rows. For each subfamily J, the largest independent set in D outside the union of
its rows has size at most 7 minus the size of J. Enlarging each row to a maximal independent
set can only shrink these available sets. Every column x must occur at least once, since
otherwise x and the seven neighbours are independent. If x occurs m times, those m rows
are all disjoint from the independent neighbourhood of x in D, so m + deg(x) is at most seven.

H1 covers 42–46 edges, H2 covers 47, H3 covers 48 and H4 covers 49. In the regular
case the original rows have size six and cannot grow. The program also permits smaller maximal
rows at 49, so it checks a sufficient larger search space.

## Completeness argument for the enumeration

A (3,k) graph is triangle-free and has no independent set of size k.

1. [replay.py](replay.py) generates (3,5) graphs through order 14 by adding one vertex to every
   preceding representative. Its neighbours must form an independent set meeting every independent
   four in the old graph. These two tests are necessary and sufficient. No graph survives at 14.
2. [generate.cpp](generate.cpp) chooses a minimum-degree vertex of degree d, breaking ties by
   minimum sum of neighbour degrees. Its n−1−d non-neighbours form a (3,k−1) graph B.
   Each of the d mutually nonadjacent neighbours has between d−1 and k−2 contacts in B.
   Thus at least d² edges lie outside B. The code enumerates multisets of these independent
   contact sets in order of increasing size. For each newly formed subfamily it checks that
   the independence number outside its union plus its cardinality is below k. Independent
   sets containing the chosen vertex are already handled by B. Each admissible graph has
   a root satisfying the tie rule, and all its contact sets occur in the enumeration.
3. For (3,6) graphs the minimum degree is at least n−14 and the maximum is five.
   At order 18 this leaves degrees four or five for the root and at most 45 edges in total.
   The enumeration produces no such graph. Consequently a (3,7) graph of order 20 has
   minimum degree at least two. Under the 49-edge cap it is at most four by averaging.
   For d equal to 2, 3 or 4 the required (3,6) bases have orders 17, 16 or 15 and edge
   caps 45, 40 or 33 respectively. These are precisely the bases generated in the log.
4. Both labelling routines refine an ordered partition by invariant neighbour counts,
   individualize every possible vertex of a deterministically selected tied cell and
   minimize the complete adjacency encoding over the leaves. An isomorphism transports
   the entire branching procedure. Conversely identical encodings give an isomorphism.
   Deduplication compares complete keys.

## Excluding all seven-row families

[extensions.cpp](extensions.cpp) enumerates maximal independent sets by Bron–Kerbosch on
the complement. It stores the part of D left uncovered by each previously chosen subfamily.
When a row is chosen, a candidate for the next row is tested against every subfamily
containing both. Tests omitting the new row were checked earlier. Singleton tests hold
since D has no independent seven. Independence numbers are computed by branching on
including or excluding one vertex, with memoization.

At an uncovered vertex, every completion must include a remaining row covering it.
Branch on the first such row in the remaining list. Earlier rows avoiding that vertex
stay eligible, and the selected row can recur. When all columns are covered the search
uses nondecreasing row order. A column already at its multiplicity bound cannot recur.
If the union of possible rows misses an uncovered vertex the branch fails. None of the
representatives reached depth seven.

[audit.cpp](audit.cpp) separately decodes every key, checks strict ordering, triangle-freeness
and absence of independent sevens. On every 1st, 3rd, 64th, 800th, 7,000th or 36,000th
record within its edge class (starting at index zero) it also runs the earlier solver.
That solver computes independence numbers for all 2²⁰ masks, enumerates maximal sets by
scanning masks and tries multisets in sorted order without column bounds or pivots.
It checks the sample independently of the fast search. The audit alone cannot detect
an omitted isomorphism class.

## Lean check and attribution

Use the [linked Lean source](https://github.com/ipt01titus/open-math-agents/blob/91d4f933ba9cf85e2aa84778e923efdb78b8333d/reductions/RamseyNumbers.ramsey_number_three_eight.R2.lean) in the Open Math Agents repository.
Its SHA-256 is `51ee8e0edaed8491ddb1fea7eac243740665e2898267474fb5bbb1a7e12a3656`.
The original check used Lean v4.33.1 with formal-conjectures at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and
`tools/oma.sh check RamseyNumbers.ramsey_number_three_eight.R2`.
The file credits the earlier witness, neighbourhood arguments and density estimates.
The second solver is adapted from this fork's earlier low-edge experiment.
Published by ipt01titus under Apache-2.0.
