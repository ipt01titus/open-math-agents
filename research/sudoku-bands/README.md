# A lower bound for minimal Sudoku puzzles and a count by erasure witnesses

Every labelled completed 9×9 grid is the unique solution of at least **162,152** distinct minimal puzzles. Weighting the individual grid bounds gives

$$N \ge 2,890,696,996,042,092,281,460,326,400.$$

This is more than 21.83 times the earlier [lower bound](../sudoku-forcing/README.md). A puzzle is minimal if it has exactly one solution and erasing any given admits an alternative. Positions and digits are labelled throughout. The target interval from 3.0 to 3.2 times $10^{37}$ remains open.

## A second result for the central and outer clue counts

Call a given *locally essential* if erasing it permits another solution that fixes every cell outside its horizontal three-row band. Let $d_H$ count the givens for which every alternative must change a cell outside that band. Define $d_V$ with the three vertical stacks. The [published 40-given minimal puzzle](https://commons.wikimedia.org/wiki/File:The_first_discovered_minimal_9x9_Sudoku_puzzle_with_40_givens.png) has $d_H=37$ and $d_V=38$. As a check, we recomputed both values by fixing the other 54 cells for each erasure.

The following are rigorous cumulative upper bounds for $d_H$. Transposition gives the same bounds for $d_V$. The checker prints all cutoffs from 0 through 8 in [expected.txt](expected.txt).

| Maximum $d_H$ | All minimal puzzles | With 23–30 givens | With 21–22 or 31–50 givens |
|---:|---:|---:|---:|
| 0 | 114230273499014013494761407528960 | 301416081036724483226320896000 | 1795706663870079739821917306880 |
| 3 | 113668159782940219013492452742184960 | 648232114941677611481163126865920 | 4287078718111006176410291041320960 |
| 6 | 8224687813927541816380212018932613120 | 167911199392023716377330069589606400 | 1406663244081199891057701910193602560 |
| 8 | 83962341784053972306982740015221391360 | 5993573294114125205561328437793423360 | 30690192279939158562909325695468011520 |

Two consequences narrow the remaining work in [reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/193242).

* If the central count reaches its proposed lower bound of $3\cdot10^{37}$, more than **98.88%** of those puzzles have both $d_H\ge7$ and $d_V\ge7$. At most twice the central entry for cutoff 6 can fail either inequality. This implication uses no assumption of independence.
* For the outer clue counts in the last column, all puzzles with $d_H\le3$ or $d_V\le3$ together account for at most **8574157436222012352820582082641920**. To meet R1's allowance of $2.5\cdot10^{34}$, it suffices to bound the remaining outer puzzles, with both counts at least four, by **16425842563777987647179417917358080**.

## Local prescriptions and minimal descendants

Fix a completed grid $G$. Within one horizontal band, fixing the other 54 cells fixes the set of three digits in each of the nine columns. Permute each column's three entries and retain fillings whose rows have distinct digits. Every such filling satisfies the box constraints because the permutations stay inside a box. These are precisely the possible band replacements. For each alternative, record its set of differing cells. A band prescription is locally unique exactly when it hits every difference. A *basis* is an inclusion-minimal such hitting set.

Every given $x$ of a basis $R$ has a difference meeting $R$ just at $x$. Therefore a proper puzzle prescribing exactly $R$ in that band has to retain every given of $R$ in every proper descendant. Deleting redundant givens terminates at a minimal descendant. Distinct prescriptions in the distinguished band thus produce disjoint sets of descendants. These claims about the project predicates are checked in [BandDescendants.lean](BandDescendants.lean).

To generate the bases, [Local.hpp](Local.hpp) removes difference sets containing a smaller difference. It branches on the first selected cell of an unhit edge, forbidding earlier choices in later branches. A partial set can be pruned if some selected cell already has no edge meeting the partial set just there. Adding more cells cannot restore a private edge. The resulting histograms contain bases of sizes 2 through 9. In any locally unique mask, locally essential cells belong to every basis contained in that mask. In particular every minimal puzzle with $k$ clues satisfies $d_H,d_V\ge k-27$.

## How many descendants can a fixed basis produce?

Use a segment to mean the three positions in one row of one box. We construct proper parents prescribing $R$ in the distinguished band and random givens in the other two. Call those two bands $A,B$ in the order in which they will be recovered.

1. For $A$, choose two given positions in each segment. Keep a choice only if the givens force the unordered digit sets of *all* segments. Each remaining position is then forced. The unordered layouts are exactly the assignments to each digit of a permutation of the three rows across the three boxes, using each box-row three times. The enumeration gives 94,080 layouts before normalizing the rows. To test a choice, compare all layouts to the native one and hit each nonempty difference mask of digit occurrences. Up to permuting rows, boxes, digits and positions inside individual segments, the native unordered layouts have two types. Indeed, each even permutation agrees once with each odd permutation, so each such pair of multiplicities sums to three at its common box-row. All even multiplicities are the same, all odd multiplicities are their complements. Interchanging parity leaves two types. There are respectively 15,768 and 14,082 admissible choices for $A$. Choose uniformly. A superset-sum transform gives the exact number of choices containing each prescribed cell mask.

2. Once $A$ is fixed, each digit of $B$ has one forbidden column in its stack. Within a segment with the correct digit set, each digit can therefore stay put or go to exactly one other position. The resulting directed graph on three vertices has no loops and exactly one directed cycle, of length two or three. Any change permuting the segment must use that cycle. Fix any two positions on it. A single given at either of these positions forces the segment. Choose a set $J$ of segments to give once, with two givens in the others. Require all unordered segment sets to be forced as in the first step, and in each single segment restrict the given to the selected pair. These conditions recover all of $B$. Finally $R$ recovers the distinguished band. Hence every parent constructed this way has exactly one solution.

3. For each $J$, a triple-valued coordinate specifies the given in a single segment or the hole in a double segment. Mark the placements which force the unordered layout. Let $d_J$ be the minimum number of marked placements remaining over all possible forbidden third positions in the single segments. For a fixed number $h$ of singles, select $J$ with probability proportional to $d_J$, discarding zeros. Select its placement uniformly among the marked ones satisfying the actual pair restrictions. If no such family exists for that type and $h$, the first-step policy is always available. The grid and all cycle pairs can be fixed before the independent random draws.

4. For a prospective descendant specifying $s_j$ givens in segment $j$, the coordinate has at most $2-s_j$ possible values in a single segment and $3-s_j$ in a double segment. A single segment with $s_j=2$ is impossible. Let $a_J(s)$ be the largest marked mass of a Cartesian product with those side lengths. Its containment probability in the second band is at most
   $$
   \frac{\sum_{|J|=h}\min(d_J,a_J(s))}{\sum_{|J|=h}d_J}.
   $$
   [rect.cpp](rect.cpp) tabulates subbox masses by taking the seven possible nonempty subsets in each three-valued coordinate. Single segments need only the six proper subsets. Row and box permutations of equal parity preserve the multiset of digit permutations, as does transposing the box-row array, which sends each permutation to its inverse. Each such operation induces a digit relabelling and segmentwise position permutations, so it preserves extrema indexed by side lengths.

5. A proper descendant must contain a local basis in each band. [profiles.cpp](profiles.cpp) aligns each band with its unordered representative, records segment-count profiles of bases and takes their coordinatewise upward closure. Maximizing the two containment bounds over the eligible profiles with a given size gives upper marginals for each band type. All probabilities in the combination are rounded **up** to multiples of $10^{-7}$ by integer arithmetic. For a fixed $R$ of size $r$, a descendant with $i,j$ clues in the other bands must satisfy $i+j\ge17-r$ by the [17-clue theorem](https://arxiv.org/abs/1201.0749). An independent pair of policies gives the product of their containment bounds. We may choose $h$ and mix the two possible recovery orders with weights in eighths. Maximize over admissible sizes after fixing a policy, then minimize over policies. Taking suffix maxima in the second band only enlarges the bound.

If this maximum probability is at most $p$, there must be at least $\lceil1/p\rceil$ distinct minimal descendants because their containment events cover every parent. Sum over the disjoint bases $R$ in the distinguished band. For each completed grid take the best of the three choices of distinguished band.

## Weighting all triples of bands

After normalizing the first row to 123456789, the middle row has 56 choices of digit sets for its three boxes. Its three segments and the three complementary bottom-row segments have six orderings each. The 2,612,736 normalized bands fall into 416 types under row permutations, stack permutations, independent column permutations within stacks, and renormalization. The code constructs their orbits exhaustively.

For a band keep the unordered digit set in each column. These column patterns fall into 44 classes under digit and allowed column permutations. A pattern is encoded, up to digit names, by sorting the nine triples of within-stack column indices of the digits. The code constructs its own list of classes from the band catalogue. Let $f_i$ count fillings of a concrete pattern by a band of native type $i$, and $c(i)$ be its column class. If $o_i$ is the normalized band orbit size, the number of labelled concrete patterns of class $a$ is
$$m_a=9!\sum_{c(i)=a}o_i\,/\sum_{c(i)=a}f_i.$$

Fix one concrete pattern of class $a$. In each stack each digit has two possible columns for the second band and must occupy the remaining column in the third. Of the 512 binary choices, exactly 56 give three digits per column in both bands. Enumerate the $56^3$ independent stack choices and classify the two resulting patterns as $b,c$. Multiply the frequency by $m_a$ to obtain $T_{abc}$, the number of ordered concrete pattern triples. Once patterns are chosen, their within-band fillings are independent. Thus the weight of the ordered native types $i,j,k$ is
$$T_{c(i)c(j)c(k)} f_i f_j f_k.$$
The check verifies symmetry of the entire tensor and independently reproduces all 6,670,903,752,021,072,936,960 labelled completed grids. See also the [Felgenhauer–Jarvis enumeration](https://www.afjarvis.org.uk/sudoku/).

## Counting masks with few nonlocal witnesses

For a fixed grid, a globally proper puzzle restricts to a locally unique mask in every band. A given counted by $d_H$ is precisely a locally redundant cell of this mask. Indeed a local erasure alternative extends to an alternative for the puzzle by retaining the other bands. Conversely any alternative confined to this band occurs among its enumerated fillings. The Lean file proves the restriction and erasure equivalences.

Enumerate every locally unique mask with at most eight redundant cells, starting from the bases. When adding a cell $x$, it is redundant. A previously essential $y$ becomes redundant exactly if $x$ belongs to every difference that was private to $y$. Redundancy never decreases under insertions. Every wanted mask is reachable by adding its cells to a contained basis, and a bit table removes duplicate masks. This gives a bivariate polynomial by the number of givens and the number of redundant cells for each native type. Multiply the three polynomials and sum with the exact grid weights. The coefficients count pairs of a grid and a mask meeting the local constraints. Every globally minimal puzzle contributes once via its unique solution, so their sums are upper bounds. The table for all clue sizes starts at 17.

## Reproduction

From a checkout containing the sibling directory `sudoku-dense-cycles`, run

```sh
python3 research/sudoku-bands/verify.py
```

The finite calculation uses Python 3, NumPy and a C++20 compiler supporting unsigned 128-bit integers. It regenerates the data in a temporary directory. Besides comparing exact outputs, it checks the redundancy counts independently on three representative bands by classifying all $2^{27}$ masks in each using a downward subset transform. The Lean module was compiled against the project's Sudoku statement using Lean 4.33.1. In a project checkout with the statement built, run `lake env lean research/sudoku-bands/BandDescendants.lean`. Its listed axioms are contained in `propext`, `Classical.choice`, and `Quot.sound`. The finite numerical enumerations are conventional computer-assisted proofs. A kernel certificate of either endpoint of the project's interval is still missing.
