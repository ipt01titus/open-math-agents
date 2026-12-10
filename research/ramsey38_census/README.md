# A constructive census for the R(3,8) formalization

This contribution builds small Ramsey graph catalogues from the empty graph and tests their use in the degree-four stratum on 22 vertices. A (3,t)-graph here is a simple undirected triangle-free graph with no independent set of size t. All orders count vertices. The contribution supports the open upper-bound step RamseyNumbers.ramsey_number_three_eight.R1.H2.

## Results

| Family | Result |
| --- | --- |
| (3,4), orders 0 through 9 | 1, 1, 2, 3, 6, 9, 15, 9, 3, 0 representatives |
| (3,5), orders 0 through 14 | 1, 1, 2, 3, 7, 13, 32, 71, 179, 290, 313, 105, 12, 1, 0 representatives |
| (3,6), order 17 | 7 graph isomorphism classes; 33 feasible trace multisets with a degree-four root, zero with a degree-three root |
| (3,7), order 22, minimum degree 4 | 3 isomorphism classes; 6 feasible trace multisets |

For the first two rows, the pinned Lean kernel checked a covering theorem for every intermediate order. Each arbitrary eligible SimpleGraph on Fin n admits an actual vertex permutation to a listed adjacency matrix. In particular there is one eligible graph on 13 vertices up to isomorphism, and none on 14. For order 17 the local kernel also checked the validity and pairwise inequivalence of the seven examples and the structural lemma that every eligible graph has a degree-four vertex. The exhaustive seven-class covering was independently computed using two constructions. The final Lean assembly for that covering had not returned a verdict when the owner's machine disconnected. The 22-vertex result is an exhaustive computation.

## Reproduction

Run `node census.mjs` with Node.js 18 or newer. It builds the first two families and glues the 17- and 22-vertex graphs. The JSON output includes a graph6 representative for each of the seven and three classes. No input catalogue or third-party package is needed.

For the Lean checks distributed here, prepare the Left to Solve formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache, then run `lake env python3 /absolute/path/to/verify.py` from that checkout. The driver creates a fresh certificate directory and checks the axioms of the resulting theorems. The original kernel run used certificates emitted by Python. The portable JavaScript emitter in this publication was exercised separately and emits the same form of finite proof obligations. Its end-to-end rerun is unconfirmed after the machine disconnected.

## Construction

To add one vertex, its neighbourhood must be independent and must meet every independent (t−1)-set in the parent. Closed Lean certificates cover all neighbourhood bit masks by an old edge, a missed stable set or an explicit permutation onto a representative. Python/JavaScript isomorphism search is outside the trusted base of the kernel proof.

For the gluing calculation choose a vertex z of minimum degree d. Its d neighbours are independent. Their traces in the remaining n−d−1 seed vertices are independent as well. If k marked neighbours are selected, the union of their traces must hit every independent (t−k)-set in the seed. The code checks this condition for every subset of marked neighbours, caps degrees at t−1, and enumerates traces as multisets with repetitions. Each final graph is checked for triangles and for a forbidden independent set separately.

On 17 vertices, a degree below three would leave at least 14 seed vertices, contradicting the empty (3,5) catalogue at 14. The maximum degree is five. A 5-regular graph on 17 vertices is excluded by parity. The two remaining cases use the 13- and 12-vertex (3,5) seeds.

For a degree-four root on 22 vertices its 17 non-neighbours induce a (3,6)-graph. Exactly one of the seven seeds produces completions. Matching by explicit vertex permutations gives 1-based records **150, 65 and 149** in the [191-record catalogue](https://users.cecs.anu.edu.au/~bdm/data/r37_22.g6). The SHA-256 of the entire comparison file was `228d886ee01b3003d90c768af57804954f7adccbca901a3eeb3c69ccc020e8c5`. The permutations in `catalogue-matches.json` map the zero-based output labels to the published labels. The graph6 records are also available on [Brendan McKay's catalogue page](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html).

## Remaining upper bound

The other minimum-degree cases at order 22 and the universal step for order 28 remain open in this contribution. The per-record Lean checks on the published catalogues reported in desk note 2243747 motivate the need for proofs of catalogue completeness.
