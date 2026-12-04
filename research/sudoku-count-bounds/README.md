# Two bounds on labelled minimal 9×9 Sudoku puzzles

Every completed grid has **at least 14,769** minimal puzzles. At most **918,431,501,796** minimal puzzles with exactly 49 clues have that grid as their solution. Multiplication by the [Felgenhauer–Jarvis grid count](https://www.afjarvis.org.uk/sudoku/) gives the following bounds for labelled puzzles.

| Count | Bound |
| --- | ---: |
| All minimal puzzles | ≥ 98,522,577,513,599,226,205,962,240 |
| Minimal puzzles with exactly 49 clues | ≤ 6,126,768,151,305,285,187,731,425,234,780,160 |
| Same 49-clue layer using only the elementary capacity inequality below | ≤ 14,144,027,099,720,970,204,324,719,210,004,480 |

The target is a two-sided bound on the total between 3.0 and 3.2 times 10^37. The distribution of minimal puzzles in the central clue counts remains open. These are ordinary combinatorial proofs with exact finite calculations. The code counts upper bounds on possible masks and uses no sampling.

## Reproduce the calculations

Run from this directory with Python 3 and a C++20 compiler supporting unsigned 128-bit arithmetic, such as GCC.

```sh
python3 lower_bound.py
g++ -std=c++20 -O3 -march=native upper49.cpp -o upper49
./upper49 --elementary
./upper49
```

The elementary run is self-contained. The last run additionally uses three independently certified capacities for one digit from the [previous certificate](../sudoku-50/sudoku_49_clue_certificate.zip). To check them, extract that archive and run its `python3 verify.py`. The two per-grid upper bounds should be 2,120,256,508,788 and 918,431,501,796, respectively.

The accompanying [Lean module](TwoDigitComponents.lean) imports the original project statement. It proves that a proper puzzle meets every nonempty union of components of a pair of digits, and proves the converse once all seven other digits are given. It compiled with Lean 4.33.1 and the project Mathlib. In that environment, run `lake env lean TwoDigitComponents.lean` with the project statement import available. The numerical estimates below use the displayed combinatorial arguments and checkers.

## Lower bound from the last two digits

Fix a completed grid and an omitted digit d. For each other digit e, make a graph on the 18 occurrences of e and d. Join their two cells in every row, column and box. Once the other seven digits are fixed, completing e and d amounts to choosing one of the two colourings independently on each connected component. Indeed each edge needs one of each digit, and any such colouring satisfies all units. The row edges pair the two colours, so a component contains the same number of occurrences of each. It contains at least two of each. A component with just one of each would require its distinct cells to share both row and column.

Let t_e be the number of components. The component sizes measured in occurrences of e sum to nine and each is at least two. Thus t_e is between one and four. The least possible product of the sizes for t_e equal to 1, 2, 3 or 4 is respectively 9, 14, 20 or 24. Write p_m for the corresponding product lower bound.

Choose e uniformly among the digits whose t_e attains the largest value m. Keep exactly one e clue in each component, chosen independently and uniformly from its e cells. Keep no d clues. For each of the seven other digits independently choose a permutation of the three stacks and omit the digit in the three boxes pairing each band with its permuted stack. Keep the six remaining copies. Each such digit is forced because each of its three missing boxes intersects a unique missing row in its band and a unique missing column in its stack. With those seven sets of positions fixed, the selected e clues orient the components. The resulting parent puzzle has the original grid as its unique solution.

Each parent contains at least one inclusion-minimal puzzle. Fix any prospective minimal descendant Q. It omits d and uses every other digit because a swap of two omitted digits would give another solution. Put k_j equal to its clue counts. Each k_j is at least t_j, since the e–d component flip applies separately to every pair j,d with all other digits unchanged. If j is chosen as the distinguished digit, containment therefore requires k_j=t_j and one clue per component. The chance of selecting those exact clues is at most 1/p_m.

For an ordinary digit, let M(k) be the largest number of the six possible omitted-box transversals avoiding k specified clue boxes. Checking the 512 box subsets gives M(0),…,M(9) equal to 6,4,3,2,2,1,1,0,0,0. A descendant has at most six occurrences of every digit and at least 17 clues by the [minimum-clue theorem](https://arxiv.org/abs/1201.0749).

If s digits tie at m and u of them have k_j=m, the probability of containing Q is at most

```text
u × product_j M(k_j) / (s × p_m × M(m) × 6^7).
```

Here all eight k_j are positive, the s tied counts are at least m, and s=8 when m=1. Maximizing over these integer counts gives the four upper bounds 10/19683, 1/1701, 2/3645 and 4/6561 in order of increasing m. The largest is 4/6561. The union of the containment events covers every parent, so at least ceil(6561/4) = 1,641 minimal puzzles omit this particular d. The nine choices of d have disjoint descendants. Each descendant also has just one completed grid.

## Upper bound for exactly 49 clues

Fix an arbitrary completed grid. A puzzle agreeing with it is encoded by nine box masks, one per digit. A set bit records a box in which that digit is blank. If a digit has no holes in a band and no holes in a stack, its clue in their intersection stays forced after erasure, since its original row and column there are both forced. Thus every mask meets all bands or all stacks and has at least three holes.

For each given clue choose an alternative completion after its erasure. Assign the clue to the new digit entering its cell. For an incoming digit only its h original blank occurrences are free to move. Index their rows and columns by the same occurrences, so its home cells are the diagonal. In a hole box b its alternative positions lie in a rectangle of r_b rows and c_b columns, where r_b and c_b count holes in that band and stack. Let E_b = r_b c_b − 1 there and zero in other boxes. This bounds the off-diagonal cells in each box.

Put E = sum_b E_b. If t off-diagonal eligible cells are originally blank, at most E−t are assigned clues. In the permutation of free columns of any witness, a moved clue arc i→j belongs to a cycle. The preceding and following arcs are originally blank because every other given stays fixed. Thus i must be the head of a blank arc, and j the tail of one. Each set contains at most n=min(t,h) indices, so at most n²−max(0,2n−h) ordered off-diagonal pairs are possible. Taking the maximum over t of the smaller of these two bounds gives the elementary capacity K. The three prior certificates improve K to 21, 27 and 25 on the orbits of masks 63, 127 and 239. Bit b corresponds to box b in row-major order starting at zero.

For every set S of boxes the number of given clues in S is at most the sum, over all digits, of min(K, sum of E_b over b in S). The checker tests all 512 subsets. This step only constrains a multiset of masks. Two additional tests bound the fraction of its digit labellings compatible with the fixed grid.

1. **One box.** Uniformly permute the nine mask tokens onto the actual digit labels. In a fixed box the categories of its nine cells are uniformly arranged. The categories are blanks, givens whose digit has no hole in the band, givens whose digit has no hole in the stack, and unrestricted givens. The two restricted categories are disjoint. After erasing a given of the first type its original digit must move to another cell of its own row in the same box. That cell was blank. The second type needs a blank in its own column in the same box. Enumerating all four-colourings of nine cells with the given multiplicities gives the exact fraction satisfying these requirements. Take the smallest of the nine box fractions. This uses no independence assumption.
2. **Four forced blank cells.** Suppose a digit has its three hole boxes in one band. In each other box the digit has no hole in the band and just one in the stack. On erasing its clue there, its replacement position is forced to be in the clue's row and in the column of its hole in that stack. This position was blank. In each stack the two forced blank cells share a column and have different original digits. The transposed case has the same property. Fix one such mask token and condition on the digit receiving it. For each choice of two stacks take the four boxes in their respective pairs. Call the sets of other mask tokens having holes in them A,B,C,D. The two actual target digits within each pair are distinct. Between the pairs there are seven possible equality patterns. For each pattern, intersect the token sets for equal digits and count injections from the resulting distinct digits into the remaining eight tokens. Divide by the falling factorial (8)_j for j distinct digits. The maximum over the seven patterns is valid for every fixed grid and every assignment of the distinguished token. Take the minimum over the available tests and the result of the one-box test. All denominators divide 9!.

For efficient enumeration the code groups masks by sorted digit multiplicity, then generates all multisets in each profile. A multiset occurs with 9! divided by the product of its mask multiplicity factorials. When the sparsest digit is unique its mask can be fixed up to band and stack permutations and transposition, with its orbit size restored. These operations preserve the calculated upper bounds for every grid. All counting and rounding use integers. Each profile is disjoint from the others.

| Clues by digit | Upper bound per grid with the certified capacities |
| --- | ---: |
| 1,6,6,6,6,6,6,6,6 | 743,881,620,564 |
| 2,5,6,6,6,6,6,6,6 | 65,902,187,682 |
| 3,4,6,6,6,6,6,6,6 | 40,300,238,556 |
| 3,5,5,6,6,6,6,6,6 | 52,582,179,078 |
| 4,4,5,6,6,6,6,6,6 | 11,920,812,444 |
| 4,5,5,5,6,6,6,6,6 | 3,844,463,472 |
| 5,5,5,5,5,6,6,6,6 | 0 |

The 49-clue bound consumes at most 24.51% of the 2.5 × 10^34 allowance for the combined outer layers in [the Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/193242). Together with the previous exclusion of 50 or more clues, a sufficient remaining condition for that allowance is that the combined count at 21–22 and 31–48 clues be at most 18,873,231,848,694,714,812,268,574,765,219,840.
