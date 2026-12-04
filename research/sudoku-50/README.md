# No minimal 9×9 Sudoku has 50 clues

A labelled Sudoku puzzle is minimal if it has exactly one completion and erasing any given cell permits another completion. The previous Lean result `minimal_clues_le_fifty` rules out 51 or more clues. This supplement excludes 50 by a finite computation. Together they give an upper bound of 49 clues. Whether any minimal puzzle has 49 clues remains open in this argument.

## Verification

To generate the eleven proof files from this repository, first run `python3 verify.py --solver /path/to/cadical`. With those files present, or after extracting the separate precomputed certificate archive, run `python3 verify.py` with Python 3.10 or later. The program regenerates eleven Boolean formulas, checks every proof from `proofs/` and recomputes the case split. No solver, package installation or network connection is needed. To regenerate the proofs, use `python3 verify.py --solver /path/to/cadical` with a CaDiCaL version supporting textual LRAT. The solver must return UNSAT for every formula. The Python checker then verifies each refutation from the generated clauses, using only unit propagation, clause deletion and derivation of the empty clause.

## Incoming digits

Fix a completed grid. For each digit record the set H of boxes in which its original occurrence is blank. The set H meets all three horizontal bands or all three vertical stacks. Otherwise the digit at the intersection of a band and stack with no holes remains forced after erasure, contrary to minimality. In particular every digit occurs as a clue at most six times.

For every clue choose a completion after its erasure in which the digit at that cell changes. Assign the clue to its incoming digit. On fixing a digit with h hole boxes, index its free rows and free columns by its original occurrences in the holes. Its original free positions are the diagonals (i,i). Every alternative used for a clue assigned to this digit puts the digit at one of the originally blank occurrences' rows and columns. Its positions there form a permutation of the columns using each hole box exactly once. The off-diagonal position of the erased clue is the only originally given position in its moved set.

In a hole box b there are at most r_b c_b − 1 eligible off-diagonal positions, where r_b counts hole boxes of H in the same band and c_b counts those in the same stack. All other boxes have zero such positions. Write E for the total. If t of these positions were blank, at most E−t can be assigned clues. An assigned arc i→j belongs to a cycle of an alternative permutation. The preceding arc ends at i and the following arc starts at j. Both are originally blank, including when they are the same arc in a 2-cycle. Thus i belongs to the heads and j to the tails of the t blank arcs. Each set has size at most n=min(t,h). Enlarging both to n elements gives at most n²−max(0,2n−h) off-diagonal pairs. Maximize the smaller bound over t.

Three finite refutations sharpen this capacity. Number boxes 0 to 8 in row-major order, with bit b indicating a hole. For masks 63, 127 and 239 the number of assigned clues is at most 21, 27 and 25, respectively. Permuting bands, permuting stacks and transposing transfer the bounds to each entire orbit. The program enumerates every permissible permutation of the h free columns. Each assigned edge e must have a witness permutation whose other moved edges are all unassigned. Enforcing this and asking for one more than the claimed capacity gives the first three unsatisfiable formulas. The antichain optimization deletes only supersets of another possible set of companion edges for the same e.

## Reduction to eight cases

Enumerate all sorted nine-tuples of digit clue counts from 0 to 6 summing to 50. The capacities can cover 50 clues only for (2,6,6,6,6,6,6,6,6). The two-clue digit's hole mask must be in the orbit of 127. Each of the other eight masks must be one full band or one full stack. Fix 127 for the first digit and enumerate all 1,287 multisets of eight strips. Digit labels can be permuted freely.

Apply two necessary box tests. For any subset of boxes, count its given cells. Each digit can supply at most the smaller of its total incoming capacity and the sum of its local eligible positions in that subset. The sum over all digits must cover the given cells.

For the second test, consider erasing a clue of a digit whose band has no holes. In its band the other two occurrences remain fixed, so the digit has to move within the erased clue's own row and box, to an originally blank cell. A digit whose stack has no holes likewise needs a blank in the same column and box. These two types of digits are disjoint by the original band/stack test. Within a box enumerate all arrangements of its blank positions. There must be enough distinct given positions of each type, and enough positions in their union, to meet these two requirements. The two box tests leave eight cases, up to the symmetries already used.

## Excluding all eight cases

For each survivor the final formula asks for a full Sudoku grid and a necessary condition on each of its 50 clues. The nine masks mark exactly which cells of the grid were blank. For each erased digit/box pair independently, demand nine possible positions for that original digit in a second grid, one per row, column and box. In each other box where it was given it must stay at its original cell. In the erased box and in every hole box it must occupy an originally blank cell. Any genuine alternative completion supplies these nine positions, so unsatisfiability excludes every minimal puzzle of that case. The first digit can be put in local row s, column r in box (r,s) by independent row permutations in each band and column permutations in each stack. This normalization preserves the masks.

The eight grid formulas all yield the empty clause. Their symmetry representatives are printed by `verify.py` and recorded in the proof filenames. The 49-clue conclusion uses the combinatorial reductions described here and the included independent checker. The separate Lean theorem establishes the 50-clue upper bound.

[Kernel-checked 50-clue upper bound](https://github.com/ipt01titus/open-math-agents/blob/31f18aa1bcea440ef4df19c59500ceecc64f4661/reductions/wp-how-many-puzzles-with-exactly-one-solution-are-minimal.R1.lean)
