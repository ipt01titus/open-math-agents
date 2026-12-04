# Counting 47-clue minimal Sudoku puzzles

A hypothetical labelled minimal 9×9 Sudoku with 47 clues must have **at least four digits given six times**. The upper bound on the number of such puzzles with any fixed completed grid is **49,479,659,898,031,321**, giving at most **330,074,048,862,503,758,426,249,846,055,538,524,160** in the labelled 47-clue layer. The [earlier exclusion](README.md) already handles 48 and more clues. The existence of any minimal 47-clue puzzle remains open here.

Each string below gives the nine clue multiplicities in increasing order. The two profiles that have fewer than four sixes are impossible. The other three listed have an exhaustive enumeration of the candidate mask tuples. Their bounds include every labelling and every arrangement of the boxes for a fixed arbitrary grid.

| Clue profile | Distinct tuples after separate strip tests | Per-grid upper bound |
| --- | ---: | ---: |
| `555555566` | 31 | 0 |
| `455555666` | 29,675 | 0 |
| `355556666` | 3,260,653 | 450,607,450,104 |
| `444566666` | 1,540,788 | 172,699,334,712 |
| `445556666` | 867,475 | 99,877,403,304 |

For the first two profiles, the nine individual band/stack intersections admit a pair of layouts for 8 and 3,757 tuples respectively. In both profiles zero tuples admit six mutually compatible layouts. For the other three rows we bound the number of compatible digit labellings. The five rows together contribute at most **723,184,188,120** minimal puzzles per completed grid, or **4,824,292,113,932,021,441,046,721,540,915,200** across all grids. This is **19.30%** of the 2.5 × 10^34 allowance for the combined outer layers in [the published reduction](https://github.com/lefttosolve2/open-math-agents/pull/193242). The other nine 47-clue profiles are included in the bound for the whole layer.

## Conditioning on four digit masks

Use the [previously proved necessary conditions](README.md) on the nine hole-box masks. A mask H has at least three holes, an incoming capacity K(H), and at most E_b eligible off-diagonal cells in box b. Its supply minus demand for a box subset S is min(K(H), sum of E_b over S) minus the number of its givens in S. Minimality requires the sum over all nine masks to be nonnegative for every S. It also requires total capacity at least 47.

Fix a sorted digit-count profile. Temporarily distinguish its nine digit tokens. Enumerate the masks of the first four, restoring the first mask's box orbit size after taking a representative. For the remaining five, count every ordered choice of masks by dynamic programming. For each of the 512 subsets S, tabulate a joint distribution of capped total capacity and total supply minus demand. Isomorphic subsets give the same distribution for the remaining five, since their masks are unrestricted within their clue counts. A suffix sum counts exactly how many choices meet both necessary thresholds after the four masks are known. A total deficit cannot exceed the 81 cells of the grid, and the five remaining digits can never demand more than 81. These facts justify truncating the tail table at ±81. Any of the subset counts bounds the number left. We can use their minimum without an independence assumption.

There is a second family of counts for the same four masks. Choose any box, permute the nine tokens uniformly onto the digits of a fixed solution, and use the necessary erasure cycles of its nine cells. The five remaining masks produce a joint distribution of capacity and the seven local cell categories in that box. The standard [box-layout enumerator](BoxCycles.hpp) counts the successful category arrangements. For unanchored category multiplicities n_i, multiply its count by the product of n_i! to obtain the number of possible token assignments out of 9!. If the rectangle of one of the first four tokens is distinguished, condition on which actual digit it receives. Move its home to the corner by row and column permutations and put its permitted rows and columns first. The remaining eight tokens are uniform, so multiply by 9 times the product of the adjusted multiplicity factorials, after subtracting one from the distinguished category. This gives another necessary-condition count out of 9!, uniformly over the actual digit chosen. Take the smallest bound from the nine boxes, the available distinguished rectangles and the subset tests for this prefix, then sum over prefixes.

To pass from ordered tokens to labelled mask assignments for the profile, multiply the average successful fraction by 9! divided by the product of the factorials of the profile multiplicities. Equivalently, one can sum over mask choices in nine slots with the profile in a fixed order and then randomly permute those slots. Each labelled mask assignment has exactly the product of the profile multiplicity factorials many preimages in this enumeration. The program performs the arithmetic in integers, floors only upper bounds on integer counts, and uses the grid count of [Felgenhauer and Jarvis](https://www.afjarvis.org.uk/sudoku/) for the global statement.

## Counting label assignments for complete strip files

For a single canonical tuple the same single-box tests apply to all nine known masks. A further test uses the complete geometry of one band, or its transposed version for a stack. In a band each digit maps its three boxes to its three physical rows by a permutation in S₃. An even and an odd permutation agree in exactly one position. The corresponding (box, row) cell group contains three digits, so their two multiplicities sum to three. Every even/odd pair gives such a cell group. Thus all three even multiplicities equal m and all three odd multiplicities equal 3−m. Permuting the rows swaps the two classes if needed. There are only the types {0,3} and {1,2}.

Normalize the rows so a distinguished digit uses rows 0,1,2 in order. Among the 15,680 possible layouts exactly 560 have type {0,3}, and 15,120 have type {1,2}. One can count before normalization by choosing which parity has the higher multiplicity, then distributing the tokens among the six permutations. Divide by the six row permutations. For a fixed native band, all normalized layouts of its type occur equally often as the tokens are assigned to digit labels, since row and digit relabellings act transitively. Therefore each surviving normalized layout accounts for 648 assignments of the nine distinct tokens in the first type and 24 in the second. If a and b layouts pass the strip cycle test in those two types, max(648a,24b) bounds the allowed assignments for any grid. For a fixed grid, consider digit permutations preserving the two intersecting strip layouts up to a row permutation in the band and a column permutation in the stack. They form a group. If an element fixes one digit, the three occurrences of that digit determine the physical row permutation and the physical column permutation, forcing both to be identities. The intersection box then determines all nine digits, so the element is the identity. The group acts freely on nine digits and its order divides nine. It is also a subgroup of each of the single-strip stabilizers just counted. If either strip has type {1,2}, the order divides 24 as well, hence is at most three. For two extreme strips it is at most nine. Every realizable pair of normalized layouts has that many token labellings, since its fibres are cosets of this group. We may normalize both layouts by the same distinguished token because row renormalization preserves the erasure tests and the number of viable layouts. For A and B eligible layouts of the specified native types, the permitted labellings are therefore at most 3AB or 9AB respectively.

[StripWeights.hpp](StripWeights.hpp) computes these counts for up to the 48,000 most frequent distinct strip signatures in the supplied files. A signature outside the catalogue receives the unrestricted counts, so the cutoff only affects tightness. For each of the eight choices of types for the three bands, use the single-strip and perpendicular-pair bounds. Each of the three stacks may choose its better type, then take the worst possible bound over the eight band-type choices. Also impose the single-box bounds. Divide by the product of factorials of identical mask multiplicities, then allow up to 72 box images. The bounds are invariant under band and stack permutations and transposition. Summing over the entire canonical file bounds its profile. For a known uniquely completable minimal puzzle every single deletion has a second completion, supplying all the cycles required by these tests.

## Reproduction

Run in this directory with a C++20 compiler supporting unsigned 128-bit integers. `verify` generates one complete canonical input per profile. Its conditional mask capacities reuse the [three LRAT refutations](../sudoku-50/sudoku_49_clue_certificate.zip). The joint checker reproduces the two exclusions. The final command reports all 14 profile upper bounds and their sum. With no input files, `upper47` reproduces the weaker four-mask bound of 57,864,094,155,547,207 per grid.

```sh
g++ -std=c++20 -O3 -march=native verify.cpp -o verify
g++ -std=c++20 -O3 -march=native grid.cpp -o grid
g++ -std=c++20 -O3 -march=native upper47.cpp -o upper47
for p in 555555566 455555666 355556666 444566666 445556666; do
  ./verify 47 "$p" > "$p.txt"
done
./grid 555555566.txt
./grid 455555666.txt
./upper47 355556666.txt 444566666.txt 445556666.txt
```

Only complete files from `verify` support a bound on a full profile. These are the SHA-256 digests of the three weighted files, including the spaces before line endings produced by the generator.

```
13b56ea988555333ce4536f75d3f5229853f27589b6c19c2b92ede09471c987e  355556666.txt
98407429f019c293e757d2f0ef5ccab8d9eb24aaf56a006ea8b22e6d2a2fb3e6  444566666.txt
15f3b80f6c86ee6be6528bbee2f1de3d3c15c933dd51f0d532201f09bf98a752  445556666.txt
```

The cycle and eligible-cell lemmas are [kernel checked](UnitCycles.lean). The finite enumerations and numerical layer bounds are certified by the combinatorial reductions and C++ programs described here. The exact numerical interval for all minimal puzzles remains open.
