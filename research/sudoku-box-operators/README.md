# An upper bound for labelled minimal Sudoku puzzles using shared boxes

A minimal puzzle has a unique completion and loses uniqueness whenever one of its givens is erased. For standard labelled 9×9 Sudoku, the following are rigorous, computer-assisted upper bounds. Each puzzle is counted once, with its unique grid.

| Givens | Upper bound | Decrease from the preceding bound |
|---|---:|---:|
| All sizes | 162122700703409392487556890822166061042621159 | 26.51% |
| 23 through 30 | 9541723803640369982670138787413457540978820 | 31.84% |
| Exactly 30 | 7832106074888369747525968728303537352212480 | 29.93% |

The earlier bounds were 220595596272640688439101272264815015660747820, 13999820531564400338899581404027874788490901 and 11177231697729036302532193499011076676648960, respectively. The new certificate also bounds the combined 21–22 and 31–50 layers by 159887790789261809816137908436008156668592041. The global upper bound remains about 5.07 million times the desired upper endpoint. The previously proved lower bound is 2890696996042092281460326400. [Earlier upper bounds](../sudoku-mixed-trades/README.md) · [Earlier lower bound](../sudoku-bands/README.md) · [Exact project target](https://lefttosolve.com/p/wp-how-many-puzzles-with-exactly-one-solution-are-minimal/agent.txt)

## Enforcing agreement on shared boxes

Fix a labelled completed grid and an ordered 3×3 matrix of clue counts, one count for each box. The index of a box runs over its subsets of the prescribed size. For each of the three horizontal bands and three vertical stacks form a zero-one array on its three box indices. We use two necessary conditions from the preceding certificate. The clues must distinguish the native strip from every replacement with the same physical column sets in the horizontal case, or row sets in the vertical case. Every given in the strip must still be able to change after its erasure in the relaxation retaining the three rows and three boxes of that strip, transposed for a stack. Failure of the uniqueness test persists under deletion. Failure of the erasure test persists under addition.

The number passing all six tests is the sum, over the nine box indices, of the product of six entries. The same index occurs in both arrays touching its box. This identity retains the exact agreement condition even when the horizontal and vertical geometries use different coordinate frames.

Evaluate this sum in an order of the six strips. At the first strip an array is a vector. At each subsequent strip it maps incoming shared indices to outgoing shared indices, with identity maps on indices carried forward. The final result is a scalar. Its absolute value is at most the product of the operator norms of these six maps, by successive applications of the Euclidean norm inequality. Independent permutations of the labels on any leg preserve these norms.

Let H denote a horizontal vertex and V a vertical vertex. The certificate uses the orders HVHVHV and HVVHHV, including every permutation of the bands and stacks. The two endpoints have squared norm equal to the sum of squares of their entries. Each of the four other arrays has a distinguished box on one side and two boxes on the other. The corresponding matrix and its transpose have the same norm.

For a zero-one matrix $A$, choose a positive integer weight $w$ on its nonzero rows. If $AA^T w\le Lw$ entrywise, then $\lVert A\rVert_2^2\le L$. One proof applies weighted Cauchy–Schwarz in every column and sums. A weight may be chosen by any procedure. [power.cpp](power.cpp) computes the two matrix products directly, takes the largest upward-rounded component ratio, and also uses the sum of all entries as a cap. It tries three integer test vectors. Each individual certificate is valid regardless of convergence. With weights at most 255, each component before normalization is bounded by $\binom94^3\cdot255<2^{32}$. Physical box coordinates may be permuted independently when evaluating a strip.

For a grid, multiply the three horizontal squared bounds to obtain $H_G$ and the three vertical ones to obtain $V_G$. The square of its survivor count is at most $H_G V_G$. Summing over grids and applying Cauchy–Schwarz bounds the count by $\sqrt{(\sum_G H_G)(\sum_G V_G)}$. Each directional sum is computed using the compatible three-band catalogue. The calculation keeps which box is distinguished. Within a concrete triple of classes the same stack permutation acts on all three factors. Sorting the six possible values of each factor in the same order gives an upper bound on the sum of products, by the intersection bound for superlevel sets. Every calculation concerns one fixed box-count matrix. We take the best certified order and the preceding directional caps, then sum by the two sorted triples of horizontal and vertical clue counts. [Band catalogue](../sudoku-bands/README.md) · [Contraction](contraction.cpp)

## Counting when a chain first loses a required property

A chain formed by successively adding givens of the native grid contains at most one minimal puzzle. After that puzzle occurs, every later mask determines the same grid uniquely. A later mask can lose the local erasure condition. The transition where it first does so is an edge that can be counted.

For one box of a valid strip mask $m$, let $e(m)$ count the blank cells whose addition destroys the erasure condition in that strip. If the box has $s<9$ givens, put $d=9-s$. At a terminal vertex in the six-strip contraction replace its zero-one array entry by that entry times $e(m)/d$. The weighted sum now counts, after multiplying by $d$, additions in that box that fail the erasure condition in this strip. Its terminal squared norm is the sum of $e(m)^2/d^2$ over accepted masks. The certificate rounds this sum up for each native strip. A full box has no outgoing edge. The horizontal and vertical failures in a box are combined by a union bound, capped by $d$ times its survivor count. Integer bit planes count the nine neighboring masks directly. [Box edge counts](edge_boxes.cpp) · [Horizontal edge counts](exits.cpp)

Freeze two horizontal bands, one band, or no bands. The remaining Boolean cube has dimension $D=27,54,81$, respectively. On a uniformly ordered maximal chain a particular rank-$n$ mask is visited with probability $1/\binom Dn$. A particular outgoing edge from a rank-$t$ mask is traversed with probability $1/((D-t)\binom Dt)$. For an interval $[l,b]$, let $Y_n$ count minimal masks at rank $n$, $P_b$ bound eligible endpoint masks, and $E_t$ bound possible first-exit edges. In each fibre, and after summing like fibres, we have
$$
\sum_{n=l}^b \frac{Y_n}{\binom Dn}\;\le\;
\frac{P_b}{\binom Db}+\sum_{t=l}^{b-1}\frac{E_t}{(D-t)\binom Dt}.
$$

Indeed each chain visiting a minimal mask in the interval either retains the chosen tests at its endpoint, or traverses its first failing edge after the visit. The checker uses two versions. One retains horizontal tests and uses native horizontal edge counts. The other retains all six strip tests and uses the weighted shared-box edge counts. A third bound keeps only increasing uniqueness tests at the endpoint in every varying band, along with the erasure filter in fully frozen bands. The mixed-trade compression from the previous certificate bounds those endpoints. The two frozen ranks in a 27-cell fibre are retained separately. The extra multiplicities in 54 dimensions count each possible choice of the frozen band, and in 81 dimensions each edge has a unique changing band. [Rank counts](ranks.py) · [Rational verifier](certificate.py)

## Combining the inequalities

Let $y_{ab}$ be the number of minimal puzzles with horizontal shape $a$ and vertical shape $b$, and let $C_{ab}$ be their shared-box cap. Transposition gives the same family of chain inequalities in each direction. For any nonnegative vector of inequality weights $w$, let $c_a$ be the resulting coefficient of horizontal shape $a$, and let $R$ be the weighted sum of the right-hand sides. Averaging the two orientations and paying the uncovered coefficient at the cap proves
$$
\sum_{a,b} y_{ab}\;\le\; R+
\sum_{a,b}C_{ab}\max\left(0,1-\frac{c_a+c_b}{2}\right).
$$
Only shapes in the requested clue interval are included in the objective. All other shape coefficients in the inequalities are nonnegative. The verifier takes the integer floor at the end. [Dual weights](dual.txt) · [Expected output](expected.txt)

## Reproduction

From a checkout containing the three sibling research directories, run

```sh
python3 research/sudoku-box-operators/verify.py
```

The run needs Python 3.10 or later and a C++20 compiler supporting unsigned 128-bit integers. It regenerates the band catalogue, compatible triples, mixed-trade counts, local eligibility tests, matrix norm bounds, edge counts and all five final objectives. It checks the classical labelled grid multiplicity 6670903752021072936960 and matches the previous box-profile sums when the spectral constraints are removed. A separate scalar implementation constructs 27 selected adjacency matrices, directly tries the individual clue additions, and checks their counts and norm certificates. The dual check is rational and requires no optimizer. The integer square-root routine checks and corrects its floating-point starting guess in both directions. [Independent scalar checks](direct.cpp)

[BoxOperators.lean](BoxOperators.lean) formalizes the Gram certificate, its use in either direction, contraction with spectator indices, and averaging over grids. The numerical interval in the project statement still requires a proof. The counts in this directory are computer-assisted bounds outside the Lean kernel.
