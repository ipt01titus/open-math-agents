# At least 19,845 minimal puzzles per completed Sudoku grid

Fix any labelled 9×9 Sudoku solution and any digit to omit. At least **2,205** distinct inclusion-minimal puzzles with that solution omit that digit. Consequently every solution has at least **19,845** distinct minimal puzzles and the global labelled count is at least **132,384,084,958,858,192,433,971,200**. This improves the [previous uniform bound of 14,769 per grid](../sudoku-count-bounds/README.md). The target interval of 3.0 to 3.2 times 10^37 remains open.

## Building uniquely completable parents

Fix a completed grid G and an omitted digit d. For each other digit j, form the graph on the 18 occurrences of j and d by joining the two in each row, each column and each box. The two colour classes in each connected component have equal size by the row matching. Each class contains at least two cells because two distinct cells cannot be in both the same row and the same column. Write t_j for the number of components. The sizes of the j-classes sum to nine. For t_j = 1, 2, 3, 4 their product is at least p_t = 9, 14, 20, 24 respectively. Interchanging the two digits on a component gives another valid grid. Once every other digit is fixed, each component admits just its two colourings. These facts also underlie the earlier [two-digit Lean lemmas](../sudoku-count-bounds/TwoDigitComponents.lean).

Choose two distinct digits e and f other than d. Select exactly one e clue in each e–d component, uniformly and independently. For each of the six digits outside {d,e,f}, independently choose a uniformly random permutation of the three stacks. Omit its occurrence in the three boxes pairing each band with its permuted stack and give the other six occurrences. Those six clues force the digit. Each missing box has exactly one available row in its band and one available column in its stack.

Index the physical columns by the rows of the **original f occurrences**, so the original placement of f is diagonal. After fixing the six digits, the only off-diagonal cells available to f are the d cells and the unselected e cells. Draw an arc i → j for each such cell in row i and indexed column j. The digraph has 18 − t_e arcs and in-degree and out-degree at most two at each vertex.

Order the nine vertices to minimize the number of backward arcs. Reversing the order shows that the minimum is at most floor((18 − t_e)/2). Moving any vertex to the end would leave exactly its outgoing arcs backward among its incident arcs, so it has at most two incident backward arcs in the minimizing order. The backward arcs give a simple undirected graph B of maximum degree two, because at most one direction between a pair can be backward. Its edge budget is eight if t_e ≤ 2 and seven otherwise.

For **any independent set H of B**, give exactly the f home cells outside H. In a completion, f occupies a permutation of the indexed columns. This permutation fixes every vertex outside H. All moved edges within H go forward in the chosen order. A nontrivial permutation cycle cannot strictly increase at every step, so all f cells are forced. Finally the e clues fix the colouring of every remaining e–d component. Thus every constructed parent has G as its unique solution, for every choice made above. [Forcing.lean](Forcing.lean) gives the finite-permutation argument and the corresponding forcing theorem for the project’s own Sudoku definitions.

## Choosing the independent set

For each edge budget, extend B to an inclusion-maximal simple graph on the same nine vertices with maximum degree two and with at most that many edges. Fix any isomorphism to a representative in [the certificate](graph_policies.json). Each representative has a distribution on its independent sets with denominator 24. Pull that distribution back to H. The following entries are upper bounds on the chance that the f clues contain any prescribed k home cells, expressed as numerators over 24.

| Prescribed k | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Edge budget 8 | 16 | 12 | 8 | 6 | 3 | 3 |
| Edge budget 7 | 16 | 12 | 8 | 4 | 2 | 2 |

Every degree-at-most-two graph is a disjoint union of paths, isolated vertices and cycles. The verifier generates their integer partitions on nine vertices, and tests whether another edge can be added. There are 11 maximal types for budget eight and 15 for budget seven. For each it checks the positive integer weights sum to 24, every proposed H is independent, and every prescribed set of one to six cells has containment mass at most the table entry. This guarantee holds conditional on the selection of the e clues.

## Counting minimal descendants

Every parent contains a minimal uniquely completable subpuzzle by finite deletion. Fix such a prospective puzzle Q omitting d. Write k_j for its clues of each remaining digit. Flipping a j–d component shows k_j ≥ t_j. Also k_j ≤ 6. Indeed, with at most two missing occurrences of a digit, some band and some stack contain three of its clues. On deleting the clue in their intersection box, its two remaining band clues force its original row in that box and its two remaining stack clues force its original column there. Deletion changes no solutions. Finally the sum of the k_j is at least 17 by the [minimum-clue theorem of McGuire, Tugemann and Civario](https://arxiv.org/abs/1201.0749).

For one of the six digits using an omitted-box transversal, the containment chance for its k clues is at most M(k)/6. Testing the 512 subsets of boxes against the six transversals gives M(0),…,M(6) = 6,4,3,2,2,1,1. For the pivot digit e, containment requires k_e=t_e with exactly one clue in each component and then has probability at most 1/p_t. For f the table agrees with M(k)/6 for k ≤ 3. For k ≥ 4 it multiplies M(k)/6 by 3/4 when t_e ≤ 2, and by 1/2 otherwise.

Let s_t count digits with t_j=t. This vector is known from G and d. A policy can choose e uniformly from a fixed nonempty class t, and f uniformly from class u excluding e. Another policy chooses (e,f) uniformly from all 56 ordered pairs. Define m_t to be the number of digits with t_j=k_j=t and b_u the number of digits with t_j=u and k_j≥4. Put n=s_u−[t=u] and h=1 for t≤2 or h=2 otherwise. For any feasible ordered pair of classes the preceding estimates give the following upper bound on the chance of containing Q.

```text
(product_j M(k_j) / 6^7) × (m_t / (s_t p_t M(t)))
                         × (1 − h (b_u − [t=u=4]) / (4n)).
```

Indeed, for each eligible e, exclude it from the choice of f. This subtracts one heavy partner exactly when t=u=4. Ineligible choices of e contribute zero. For the uniform ordered-pair policy average these bounds with weights s_t n/56. For each fixed s, maximize each policy's bound over all possible Q profiles, then take the smallest of these maxima. The chosen policy depends only on G and d. Taking the maximum over s gives exactly **125/275562** as the worst of these upper bounds. The checker enumerates sorted multisets of eight pairs (t_j,k_j), using integers for every comparison and exact fractions at the final step.

The containment events cover every parent. Their probability sum is therefore at least one, so at least ceil(275562/125) = **2,205** distinct minimal puzzles omit d. A uniquely completable puzzle cannot omit two different digits, since globally interchanging them would preserve all clues. The nine choices of d count disjoint sets. Puzzles for different completed grids are disjoint by uniqueness. Multiplying 9 × 2,205 by the [Felgenhauer–Jarvis count of labelled grids](https://www.afjarvis.org.uk/sudoku/) proves the stated total.

## Reproduction

Run `python3 verify_lower.py` in this directory with Python 3.10 or later. It checks all graph policies and all numerical bounds using the standard library. The graph and covering arguments above connect those finite checks to Sudoku. With the pinned project statement and Mathlib on the Lean search path, run `lake env lean Forcing.lean` to check the forcing theorems and print their axiom dependencies. The global numerical inequality uses the written proof, the supplied checker and the two cited enumerations.
