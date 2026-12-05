# Counting mixed Sudoku trades and bounding minimal puzzles

For labelled 9×9 Sudoku, the finite certificate gives the following bounds. A puzzle is minimal when it has a unique solution and deleting any given admits a second solution.

| Quantity | Result |
|---|---:|
| Minimal puzzles, all clue counts | ≤ 220595596272640688439101272264815015660747820 |
| Minimal puzzles with 23 through 30 givens | ≤ 13999820531564400338899581404027874788490901 |
| Minimal puzzles with exactly 30 givens | ≤ 11177231697729036302532193499011076676648960 |
| Pairs of a labelled completed grid and a qualifying eight-cell support, defined below | = 21953908949192901918720 |

The upper bound on the central interval is 40.43% below the bound of 23501494862159800158028722761734739396935680 obtained by applying the chain inequality at rank 30 to horizontal band uniqueness alone. At rank 30 the improvement is 52.44%. Over all sizes the upper bound is 6.42 times smaller than the completed-grid count times the largest binomial coefficient in dimension 81. The [project target](https://lefttosolve.com/p/wp-how-many-puzzles-with-exactly-one-solution-are-minimal/agent.txt) remains open.

## The eight cells

Choose two rows in one band, a third row outside it, two columns in one stack, and a third column outside it. In their 3×3 intersection erase every cell except the intersection of the exceptional row and exceptional column. There are 2,916 position patterns. We count a grid and pattern if fixing all other 73 cells gives exactly two completions differing on all eight erased cells.

In each of the two completions the exceptional row has just two erased positions, whose digits must exchange. Call them $a,b$. In the band containing the six other erased positions, the two main columns must change their band digit sets by that same transposition. The exceptional column keeps its band set. The third column of the main stack also keeps its band sets under the transposition. Indeed within a stack each digit occupies each band once across the three columns. The two digits exchange their bands in two columns, so their bands in the remaining column agree. The remaining third band is unchanged.

For the six-cell rectangle we enumerate all fillings agreeing outside it in each of its two column systems and require precisely one in each. For the two-cell row, the exchange and its native filling are the only possibilities. These tests are sufficient and necessary for the stated two-completion class. The active stack, digit pair, six-cell band and two-cell band are all determined by the pair of grids. In the weighted enumeration their contributions are the product of the six-cell count, the two-cell count and the number of native fillings in the third band, summed over the two possible assignments of the active bands.

By row and column symmetry each fixed pattern qualifies in exactly 7528775359805521920 completed grids. Across all patterns the mean is 3.2909947 per grid. Dividing the incidence by two gives the number of distinct 73-given puzzles in this class. Each has two solutions.

The number of possible six-cell exchanges per native band is at most 18 in the exhaustive catalogue. Each determines at most one exceptional row in a completed grid since the entering digit already occurs exactly once in the affected physical column. Thus a grid has at most 54 qualifying supports. To bound the union of the excluded $k$-clue masks, let $I$ be the incidence above and $u=\binom{73}{k}$. For one fixed support take the largest 53 overlap sizes $o_j$ with the other position patterns. Their multiset is independent of the initial support. If $X$ counts qualifying supports missed by a mask, its sum over all grid/mask pairs is $Iu$. Its sum of squares is at most $I(u+\sum_j\binom{65+o_j}{k})$. Cauchy's inequality now bounds the number of pairs with $X>0$ from below. At 25 clues this one shape excludes at least 38100272996306259166678591624219840215669 pairs, over 1.0865% of the full grid/mask population at this rank. A count of pairs weighs a puzzle by its number of solutions.

## Recombining three bands

For a horizontal band keep the unordered set of three digits in each physical column. Three such patterns whose corresponding digit sets partition each column can be filled independently, since rows and boxes lie inside individual bands. We regenerate the 416 band types, 44 column-pattern classes, and the symmetric tensor $T_{abc}$ of ordered concrete pattern triples as in the [band catalogue](../sudoku-bands/README.md). The native fillings reproduce the [labelled grid count](https://www.afjarvis.org.uk/sudoku/) of 6670903752021072936960.

For each of 36 digit pairs and each of three stacks, transpose the pair in the three column patterns of that stack. The three new sets in each column still partition the digits. Every collection of compatible fillings of the new bands therefore gives a global solution. If any column pattern has changed this solution differs from the native one. The operation changes either two or three bands, or leaves all three patterns fixed. The last case is discarded.

For a concrete pattern of class $c$, write $U_c(k)$ for the number of pairs consisting of a native filling and a $k$-clue mask that distinguishes that filling from all other native fillings. For a test $h$ let $A_{c,h}(k)$ count these pairs whose mask also fits at least one filling of the altered pattern. [local_counts.cpp](local_counts.cpp) computes these unions exactly by inclusion–exclusion. For each alternative filling the condition is that the mask avoids the cells of difference. Merging identical unions of difference sets gives a short signed coefficient table. Row permutations give a factor of six after sorting the first column. Two direct, full $2^{27}$-mask checks compare this computation to an independent downward subset transform.

### Removing redundant givens

Every given of a globally minimal puzzle must admit a changed value when it is erased, even in the relaxation retaining only its band's givens, row rules and box rules. A cell in a three-cell row segment with another blank can change by exchanging with that blank. In a full segment an erasure allows a change exactly when some unordered band layout admits all the other givens while omitting the native digit from that segment. Each digit visits the three rows in a permutation across its three boxes. Enumerating these permutations with segment capacity three gives 94,080 layouts and two unordered native geometries up to the relabellings in the band catalogue. Downward subset transforms on the 24 cells outside a full segment compute the erasure test for all masks. [check.cpp](check.cpp) compares 200 masks to feasibility searches which assign digit permutations under the remaining segment capacities.

Let $V_c(k)$ count the pairs surviving native uniqueness and this necessary minimality test. The number among them that still fit test $h$ is at least $\max(0,A_{c,h}(k)-U_c(k)+V_c(k))$.

### Overlapping mixed trades

Fix the three column patterns and three clue sizes. For each band its universe is a finite set of filling/mask pairs of that rank. The pairs rejected by a given mixed test form a Cartesian product. To lower-bound a union of such products, replace all factor sets in one coordinate by initial segments of one common order of the same cardinalities. With the other two coordinates fixed, their union has at least the size of the largest contributing set. Compression can only decrease the union. Repeat in the two other coordinates.

For efficient integer summation, score each active band test by the integer part of $16 A(9)/U(9)$, capped at 15. At each threshold take the pointwise minimum of the 28 counts over all active tests with at least that score. For every concrete triple and each possible set of active bands, retain the highest threshold attained in all active coordinates by a single test. The unchanged coordinate uses its full universe. The resulting at most four boxes are nested in each single coordinate after compression. Inclusion–exclusion on the boxes uses the minimum threshold in every intersection. This gives an upper bound on survivors in the whole population. All 108 choices are inspected for every compatible concrete column-pattern triple. Ordered triples are weighted before consolidating symmetric terms. The score affects the tightness only. It is never substituted for a probability.

## Box counts in both directions

Fix a 3×3 matrix of the numbers of givens in the nine boxes. For a column class $a$, compute the exact number of filling/mask pairs surviving both local tests for each ordered triple of box counts. In a concrete triple of column classes, average over the six simultaneous permutations of physical stacks. Each factor takes the six permutations of its own triple, possibly correlated with the other two factors. An upper bound for the sum of the products pairs the three sorted lists of six counts in the same order. This follows by summing intersection sizes of superlevel sets, each bounded by the smallest contributing size. The tensor $T$ then yields a horizontal upper bound depending on the three sorted row profiles. Transposing the box-count matrix yields a vertical upper bound for exactly the same population. We use their minimum for each matrix.

[box_transfer.cpp](box_transfer.cpp) carries out the contractions in unsigned 128-bit arithmetic. Every tensor weight is divisible by 120960 and every local count by six. After these exact divisions, even the six-term final sum is bounded by $6G\,126^9/(120960\cdot6^3)<2^{128}$, where $G$ is the grid count. The intermediate first contraction is checked before conversion to 64 bits. The per-grid average for each matrix is rounded upward to an integer. The enumeration uses the multiplicity of each ordered arrangement of the three rows, and retains upper bounds by sorted band-size triple.

## Counting only minimal elements

Fix a completed grid and the clues in two bands. In the remaining 27 cells the possible minimal puzzles form an antichain. Along a random maximal chain a specified $n$-cell mask occurs with probability $1/\binom{27}{n}$. If a chain contains a minimal puzzle, every later mask is uniquely completable. At the endpoint we retain the irredundancy filter for the two fixed bands, and the increasing uniqueness filters in the varying band. The compressed product calculation bounds this endpoint population. Fixed bands carry their actual number of clues throughout. Averaging over the three choices of varying band lets the checker use the sorted tensor.

For details of the final integer certificate let $y_\lambda$ count minimal puzzles with sorted band sizes $\lambda$. A shape has multiplicity $m$ at size $n$, and the frozen clues then number $d=\sum\lambda-n$. Its coefficient in a direct constraint at $(d,n)$ is $m$. At a chain endpoint $(d,b)$ with $b\ge n$ it is $m\binom{27}{b}/\binom{27}{n}$. Right sides count all three choices of varying band before division. The box-count computation supplies individual caps $C_\lambda$. For nonnegative weights $w$ and these constraints $Ay\le b$, summing gives the rigorously valid bound
$$\sum_\lambda y_\lambda \le w^Tb+\sum_\lambda C_\lambda\max(0,1-(w^TA)_\lambda).$$
The sum ranges over the requested clue counts. A linear program helped choose the weights in [dual.txt](dual.txt). [certificate.py](certificate.py) verifies them using rational arithmetic, including every residual term. Verification requires no optimizer.

## Consequence for reduction R1

Write $d_H$ for the number of givens for which every erasure alternative changes a cell outside that given's horizontal band, and $d_V$ for the analogous vertical count. Local redundancy with the other 54 cells fixed counts exactly these givens. For $d_H\le3$ the checker enumerates masks upwards from local bases as in the earlier certificate, discards internally forced clues and evaluates up to eight actual alternative fillings per test and native band. A fixed representative and its chosen fillings are transported to each concrete native band. Every retained alternative is genuine. Compressing separately for each pair of clue and redundancy ranks gives the upper bounds in [expected.txt](expected.txt).

In the R1 outer layers, 21–22 or 31–50 clues, the union $d_H\le3$ or $d_V\le3$ now contributes at most **6901259713001119886487982662021120**. This is 19.51% below the previous bound for the same class. An upper bound of **18098740286998880113512017337978880** on the remaining outer puzzles suffices for R1's allowance of $2.5\cdot10^{34}$. Transposition and a union bound suffice for this implication. [Reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/193242)

## Reproduction and verification

From the research branch run

```sh
python3 research/sudoku-mixed-trades/verify.py
```

The calculation needs Python 3.10 or later and a C++20 compiler with unsigned 128-bit integers. It regenerates the source catalogue, checks all recorded outputs, tests the concrete eight-cell example with a Sudoku solver, and checks the global grid multiplicity. The exact cutoff bounds are conventional computer-assisted mathematics. [MixedTrades.lean](MixedTrades.lean) was separately checked with Lean 4.33.1 against the original project statement. It proves band gluing, exclusion by a second completion, necessity of an erasure witness in a relaxation, and the antichain implication. The axiom list is contained in the three allowed by the project. A formal proof of the numerical project interval is still missing.
