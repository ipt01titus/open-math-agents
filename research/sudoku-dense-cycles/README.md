# Unit cycles in dense minimal Sudoku puzzles

A minimal puzzle has a unique completion and loses uniqueness whenever one of its givens is erased. We count givens in an ordinary labelled 9×9 Sudoku with 3×3 boxes. The two layers considered here have 49 and 48 givens. The question posed by Left to Solve is whether the **total** number of minimal puzzles lies between 3.0 × 10³⁷ and 3.2 × 10³⁷.

**No minimal puzzle has 48 or 49 givens.** Combined with the preceding exclusion of 50 or more, every minimal 9×9 Sudoku has **at most 47 givens**. The exact largest possible number remains open in this argument. The published example with 40 givens at the end of this note provides a positive control.

The [47-clue follow-up](layer47.md) excludes two digit-count profiles and gives rigorous upper bounds for the whole 47-clue layer and for three further profiles. The [companion lower-bound proof](../sudoku-forcing/README.md) applies to every completed grid.

| Number of givens | Distinct mask tuples after separate strip tests | Each of the nine intersections admits a pair | All six strips have a simultaneous assignment |
| ---: | ---: | ---: | ---: |
| 49 | 0 | 0 | 0 |
| 48 | 49,838 | 1,690 | 0 |

For 48 givens the checker distinguishes the following digit-count profiles. Each string lists the nine clue counts in increasing order.

| Profile | Distinct mask tuples after separate strip tests |
| --- | ---: |
| `066666666` | 5,847 |
| `156666666` | 22,881 |
| `246666666` | 1,104 |
| `255666666` | 1,866 |
| `336666666` | 2,481 |
| `345666666` | 12,421 |
| `355566666` | 3,051 |
| `444666666` | 163 |
| `445566666` | 24 |
| `455556666` | 0 |
| `555555666` | 0 |

The SHA-256 digest of `masks48.txt` as emitted by the complete run is `1beed2cc20685b58ece353c8c66cad9ff969eb1aad01b9773360c69ddacbee40`. A second enumeration using different symmetry restrictions produced the same file after canonicalization. Twelve sample tuples passing all nine pairwise checks were also independently refuted by the earlier grid SAT encoding, with the LRAT derivations replayed. The complete exclusion uses the exhaustive six-strip check.

## Reproduce the finite checks

From this directory, compile with a C++20 compiler supporting unsigned 128-bit arithmetic, such as GCC. Route the first program's standard output to a file. Profile counts and final totals go to standard error. The second program writes any fully compatible tuple to standard output.

```sh
g++ -std=c++20 -O3 -march=native verify.cpp -o verify
g++ -std=c++20 -O3 -march=native grid.cpp -o grid
./verify 49 > masks49.txt
./verify 48 > masks48.txt
./grid masks48.txt
```

The [preceding supplement](../sudoku-50/README.md) contains the proofs used for three single-digit capacities, and for the exclusion of 50. Its stand-alone archive includes the LRAT proofs. Run its Python verifier as well. The [Lean reduction](https://github.com/ipt01titus/open-math-agents/blob/31f18aa1bcea440ef4df19c59500ceecc64f4661/reductions/wp-how-many-puzzles-with-exactly-one-solution-are-minimal.R1.lean) proves that no minimal puzzle has more than 50 clues.

## Why erasure forces cycles

Fix a solution grid. For each given cell x, minimality supplies a second completion after erasing x. The digit at x must change, since otherwise that completion would solve the original puzzle. In each row, column or box containing x, match each digit in the original grid to its new cell. This permutation has a nontrivial cycle through x. Every other cell on this cycle was originally blank. A digit moving along an edge cannot conflict with a given that was retained. [UnitCycles.lean](UnitCycles.lean) proves these statements for the project's own Sudoku definitions. With the problem's statement module available, run `lake env lean UnitCycles.lean`. The same file proves the rectangle condition: in every unit through a changed destination, the original occurrence of its new digit was blank or erased. Applying this to its row and column gives both restrictions simultaneously. The axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.

Represent a puzzle relative to its solution by nine masks H, one per digit. Bit b marks a box in which that digit's original cell was blank. Number boxes row by row from zero. Each H meets all three bands of boxes or all three stacks. Otherwise the digit at the intersection of a band and a stack without holes would remain forced after erasure, since it must stay in the same row, column and box. Each digit therefore contributes at most six givens.

## Generating masks

Assign each erased given to its **incoming** digit in a chosen alternative completion. That digit is different from the erased one, so all of its own givens stay fixed. Its free rows and free columns are indexed by its h original hole occurrences. Its home cells lie on the diagonal of this h-by-h array. Its placements in any such witness form a column permutation which uses every hole box exactly once. In hole box b there are at most E_b = r_b c_b − 1 eligible off-diagonal cells, where r_b and c_b count holes in its band and stack. Elsewhere E_b = 0.

The preceding supplement derives an upper bound K on the number of assigned givens. For t originally blank eligible off-diagonal cells and n = min(t,h), the bound is the smaller of ∑E_b − t and n² − max(0,2n − h). The predecessor and successor of an assigned edge on the permutation cycle have to be blank. Its two indices therefore come from two sets of size at most n, with diagonal pairs unavailable. Maximize over t. Three LRAT refutations give additional upper bounds of 21, 27 and 25 on the symmetry orbits of masks 63, 127 and 239.

[SmallCapacities.hpp](SmallCapacities.hpp) enumerates legal permutations for each shape with at most 25 eligible edges. For any edge set B, form U(B), the union of all permutation supports contained in B. For each B count edges e outside B such that e belongs to U(B ∪ {e}). Taking B to be the originally blank eligible cells shows that the maximum of this count is an upper bound on the number assigned. A subset transform computes U. For every subset S of boxes the number of givens in S must be at most the sum, over the digits, of min(K, ∑_{b ∈ S} E_b). In each box the sum of r_b c_b over digits having a hole there must also be at least nine. Indeed the number of givens there is nine minus the number of holes, and each requires an incoming eligible off-diagonal cell.

[BoxCycles.hpp](BoxCycles.hpp) discards impossible layouts of an individual box. A digit whose own cell was blank can move only inside the rectangle of its hole rows and columns. For the erased given, also include its own row and column. The seven broad cell classes allow movement in the home row, the home column or anywhere, plus immobility for some holes. Try all assignments to the nine cells. For each given require a directed cycle through it, using only original holes as intermediate vertices. Repeat with each available proper rectangle as a distinguished cell whose exact dimensions and membership in the rectangle are known. Row and column permutations can put the distinguished cell at the corner (0,0) and its available rows and columns first. The other cells retain their broad classes. Failure for even one of these necessary tests excludes the tuple.

One last test concerns a six-clue digit with all three holes in one band. In each of its six given boxes its destination on erasure is forced to the intersection of the clue's original row and the column of its hole in that stack. This target cell was blank. Its original digit must be mobile in that box: if that digit's allowed rectangle has size one it is forced to occupy the same cell in the alternative. The two targets within each stack are in one column and have different original digits. The test checks that each target has a candidate and their union contains at least two digits. Transposition gives the same test for holes in one stack.

[verify.cpp](verify.cpp) generates all nondecreasing digit clue-count profiles of the specified total, then every tuple meeting the above conditions. Within a clue-count class, order masks by decreasing capacity and then by mask number. Generate multisets with replacement. Each next mask is chosen least in its orbit under the subgroup of the 72 box maps that fixes the prefix pointwise. To see coverage, take the lexicographically least sorted image of the whole tuple under all box maps. A prefix-fixing map taking the next mask to a smaller one would decrease the sorted image, since capacity and clue count are invariant. Thus the least image passes every restriction. Digit labels can be permuted. Only surviving tuples are canonicalized under all 72 box maps and digit relabelling.

## Testing common rows and columns

A band consists of three boxes. For each digit record its row index in each box. The three indices are a permutation of 0,1,2. In each (box,row) group there are exactly three digits. After permuting the physical rows so one distinguished digit uses rows 0,1,2 in order, exactly **15,680** such band layouts remain. A transposed stack admits the same representation. Each of the six strips may normalize its rows or columns independently.

[StripLayouts.hpp](StripLayouts.hpp) tests every layout against the cycles in its three boxes and three physical rows. Within box s, a moving digit can reach only row groups corresponding to hole boxes in that band, plus its own row on erasure. A change of cell within its home row also requires another free column, which exists only if that stack contains a hole other than the home box. In a physical row, moving to a different box requires a hole of the digit in that destination box. Remaining within the box again requires another free column. For each given in each of the six units, the destination graph must contain a nontrivial directed cycle through the given with only original holes as intermediate vertices. The tests allow different cycles for different units and therefore are necessary even when they do not suffice to build a single alternative completion.

[grid.cpp](grid.cpp) then keeps the digit labels consistent across all six strips. At the intersection between a band and a stack, every row group and column group must have exactly one digit in common. This determines all nine original cells of that box. For every digit intersect its permitted rows with its permitted columns, remove its own cell, and require the box cycles again with this exact rectangle. First test whether each of the nine boxes admits any pair of strip layouts. Finally choose one common layout for each of the six strips, requiring all nine intersections to pass simultaneously. The search tries each choice of the smallest remaining domain and discards incompatible choices only in perpendicular strips. Every minimal puzzle supplies a complete assignment. Exhausting this search without an assignment excludes the corresponding mask tuple.

The kernel checks the unit-cycle theorem. The reductions from masks to finite enumeration are ordinary combinatorial arguments. The programs use integer arithmetic throughout.


## Positive control

The [published 40-clue example](https://commons.wikimedia.org/wiki/File:The_first_discovered_minimal_9x9_Sudoku_puzzle_with_40_givens.png) gives the following digit masks. Digits are ordered 1 through 9. On this input the joint search must return one survivor. A separate exact Sudoku search found one completion for the original puzzle and at least two for each of the 40 possible single-clue deletions.

```sh
echo '210 146 316 508 73 73 43 35 511' > control40.txt
./grid control40.txt
```
