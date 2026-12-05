# Counting minimal Sudoku puzzles using indispensable clues and shared boxes

For standard labelled 9×9 Sudoku let $N$ count puzzles with a unique completion for which erasing any given admits a second completion. Each puzzle enters the count once, with its unique grid. We obtain the computer-assisted upper bounds below.

| Givens | Upper bound | Decrease from the preceding certificate |
|---|---:|---:|
| All clue counts | 111766227312477423667795165325550538154225588 | 31.06% |
| 23 through 30 | 7888208202395715213140369646697753966843937 | 17.33% |
| Exactly 30 | 6004603266972874011994090577526238672650240 | 23.33% |
| 21 and 22 | 2557653479224101865197392324853374102861 | 18.02% |
| 31 through 50 | 111755984623796498902419448707318513777528905 | 30.10% |

The previous global upper bound was 162122700703409392487556890822166061042621159. The new bound is about 3.493 million times the desired upper endpoint of $3.2\cdot 10^{37}$. The previous lower bound is $2,890,696,996,042,092,281,460,326,400$. The target requires both an upper and a lower bound. [Previous upper bounds](../sudoku-box-operators/README.md) · [Previous lower bound](../sudoku-bands/README.md) · [Formal target](https://lefttosolve.com/p/wp-how-many-puzzles-with-exactly-one-solution-are-minimal)

## Two tests for the same erased clue

Fix a labelled solution grid and erase a given at cell $x$. Minimality supplies a second completion that differs at $x$ and agrees with every remaining given. In this completion the original digit of $x$ occurs at another cell $y$ of the same box. If the three-row band forces that digit to stay in its original row, and the three-column stack forces it to stay in its original column, then $y=x$. This excludes the mask. Both tests can use arbitrary relaxations that include every genuine alternative.

The horizontal computation uses all 94,080 assignments of digits to box-rows in the three boxes of one band. An assignment must put each digit once in each row and each box, with three digits per box-row. Its permissible fillings include every globally valid completion. For each given, give the band score 2 if the digit cannot change rows. Give it score 0 if some allowed assignment moves it to another row with its original physical column vacant in the destination row of the box. In every other case give it score 1. In the 0 case the digit can occupy that vacancy in the unordered relaxation. Transpose the construction for stacks.

In a minimal puzzle the sum of the two scores of each clue is at most 2. A genuine destination in the original row gives vertical score 0, and a destination in the original column gives horizontal score 0. A destination changing both gives each score at most 1. Thus for $k$ clues and total directional scores $h,v$ we have $h+v\le 2k$. For every integer $t$, each puzzle satisfies $h\le t$ or $v\le 2k-t-1$. Transposition identifies the two marginal distributions. The certificate uses exact eligible band score counts, upper-bounds each marginal by both the histogram and the corresponding minimal-puzzle count, and sums a selection of those valid caps. [Score enumeration](score.cpp) · [Lean lemmas](PrivateClues.lean)

## Agreement on one or two chosen clues in a shared box

For a fixed grid and a fixed ordered matrix of nine box ranks, start with the six zero-one strip tensors from the previous certificate. They require a strip mask to be locally unique under replacements preserving the outside, and its givens to pass the erasure test in the relaxed strip. Each box index is the exact subset of its nine positions of the prescribed rank. Fuse one horizontal and one vertical tensor across their shared index. One may discard products with simultaneous forced axes at any of their shared clues when bounding minimal puzzles.

Write $M,M'$ for marked-box subsets of size $s$. In a single strip let $G(M,M')$ count exterior masks admitted by both. For $x\in M$ let $F_x$ count the same exterior masks for which $x$ is axis-forced at $M$. Define $F_{xy}$ by requiring both flags in that strip. In the expansion of the squared Frobenius norm of the fused tensor the two shared indices are $M,M'$. Dropping the restrictions at $M'$ enlarges this nonnegative sum. Keeping just the restriction at $x$ leaves the summand $G_H G_V-F_{H,x} F_{V,x}$. Keeping two restrictions applies inclusion-exclusion and adds the term $F_{H,xy}F_{V,xy}$. Average over a uniformly chosen clue, or pair of clues, of $M$. An average of relaxed upper bounds is still an upper bound.

For the single-clue sum the bilinear form is $J=\mathrm{diag}(1,-1)$ on $(G,F_x)$. The real symmetric matrix
$$
B_q=(1-q^2)^{-1/2}
\begin{pmatrix}1&-q\\-q&1\end{pmatrix}
$$
preserves $J$. Apply ordinary Euclidean Cauchy–Schwarz after this change of coordinates and across all $M,M',x$. The two-clue calculation uses $J\otimes J$ and $B_q\otimes B_q$ on $(G,F_x,F_y,F_{xy})$. Both strips of a matched pair must use the same $q$.

In the one-clue calculation put $A=\sum G^2$, $B=\sum G F_x$, $C=\sum F_x^2$. The first sum is over ordered $M,M'$ and the last two also sum over $x\in M$. The local squared factor to use in the grid contraction is the square root of
$$
\frac{(1+q^2)(sA+C)-4q B}{s(1-q^2)}.
$$
For two clues write $(g,a,b,c)=(G,F_x,F_y,F_{xy})$. Summing over $M,M'$ and unordered pairs in $M$ gives the moments
$$
A_2=\sum(g^2+a^2+b^2+c^2),\quad
B_2=\sum(a+b)(g+c),\quad C_2=\sum(gc+ab).
$$
The corresponding quantity under the square root is
$$
\frac{(1+q^2)^2A_2-4q(1+q^2)B_2+8q^2 C_2}
{\binom{s}{2}(1-q^2)^2}.
$$
For $s=0$ use the unflagged bound $\sqrt A$, and for $s=1$ use at most one clue. All moments are invariant under a simultaneous permutation of the native box positions. Both orientations may therefore compute their own local factors in different coordinate frames before Cauchy–Schwarz. The actual agreement and the choice of common clue are imposed in physical coordinates in the proof. [Marked moments](flaggram.cpp) · [Integer square-root bounds](moments.py)

Two contraction arrangements are used. Fusing the first and last adjacent horizontal–vertical pairs of either previous strip order gives two endpoint Frobenius norms and two intervening operator norms. Alternatively match all three bands bijectively to the three stacks. The remaining graph is a triangle with two indices per edge. Group these indices to obtain a trace of a product of three matrices, bounded by the product of their Frobenius norms. The square of each fused norm is bounded by the product of the two local factors just computed. Cauchy–Schwarz across grids and the prior 44-class transfer bound the resulting products. Scaling and upward integer rounding are applied before summing. We enumerate 4,105,159 orbit representatives for the admissible ordered box-rank matrices. For each matrix we take the minimum over the preceding directional and operator bounds, all admissible fusion orders, an unflagged bound, and three rational policies with either one or two distinguished clues. The integer ceiling commutes with the minimum. The matrix key is checked on every pass before the contributions are aggregated by the two strip-rank shapes. Bounds using forced-clue exclusions apply to minimal puzzles. Bounds for general proper masks use only unflagged contractions. [Fusion and grid transfer](fusion.cpp) · [Previous operator bounds](../sudoku-box-operators/README.md)

## Following a proper mask as givens are added

For a fixed grid, a proper mask uniquely determines the grid. A *private* given of a band mask has a different native band completion after its erasure, keeping the other 54 cells fixed. The same completion witnesses that every proper submask of the endpoint includes that given. We enumerate these private givens for every locally unique mask of every band type. The ordered band-rank variables $p$ count globally proper masks satisfying specified erasure filters. The variable $y$ counts minimal masks. Symmetries remove equivalent orderings, but all final counts retain the labelled positions and digits. [Private-given counts](removable.cpp) · [Grid populations](populations.py)

Fix two band ranks, vary the third from $n$ to $k=n+d$, and count inclusions across these ranks. Each source admits $D=\binom{27-n}{d}$ possible additions. Every surviving inclusion has a nonminimal target, and none of its $d$ new givens can be private at the target. A target with $e$ private givens can receive at most $c_e=\binom{k-e}{d}$ such inclusions. For any nonnegative threshold $T$, if $U_e$ bounds the available target populations and $E$ bounds the total failed inclusions, double counting gives
$$
D p_n+T(y_k-p_k)\le E+\sum_e U_e(c_e-T)_+.
$$
The target weights decrease with $e$, so any independent bound on their total may be spent starting at the smallest $e$. When the varying strip is unfiltered and all selected filters lie in frozen bands, $E=0$.

For a one-cell step we count the actual number $j$ of erasure-filter losses at every eligible source mask. Lowering its nominal outdegree from $D$ to $D-b$ replaces the total loss charge by $\sum_j U_j(j-b)_+$. The source population can be capped by the available budget, starting at its largest $j$. For steps of length $d>1$ into a filtered band, average over the $d!$ possible orders of the additions. If $E_r$ bounds the number of one-cell first-exit edges at rank $r$ in the varying band, an upper bound for $E$ is
$$
\sum_{j=0}^{d-1} E_{n+j}
\frac{\binom{n+j}{j}\binom{26-n-j}{d-j-1}}{d\binom{d-1}{j}}.
$$
For each first-exit edge the binomials choose the initial subset and final superset. The fraction $1/[d\binom{d-1}{j}]$ is the share of orders realizing that edge. Dropping restrictions on the prefix and suffix can only increase the estimate. The one-cell loss histogram recovers every previously checked edge total in all 416 band types. [Loss spectra](loss.cpp) · [Edge checks and transfer](loss_counts.py)

The system also tests an endpoint antichain inequality in 54 or 81 varying cells. Below a proper endpoint of size $b$ with $e$ private givens, all minimal ancestors form an antichain of subsets of the remaining $b-e$ cells. For ranks $l\le n\le h$ and an integer $e_0\le l$, weight rank $n$ by $1/\binom{b-e_0}{b-n}$. By the random-chain antichain bound, the total is at most the maximum of $\binom{b-e}{b-n}/\binom{b-e_0}{b-n}$ over those ranks. The ratio is monotone, so one of the endpoints attains the maximum. Summing over possible supersets gives the coefficients used in the code.

## Exact verification

For a finite system $Az\le b$ with $0\le z\le u$, any nonnegative rational row weights $w$ certify
$$
c^Tz\le w^Tb+\sum_i u_i\max\{0,c_i-(A^Tw)_i\}.
$$
The checker reconstructs the inequalities, evaluates this expression as a rational number and takes its integer floor. Optimizer tolerances do not enter the certificate. The compressed weights decode to JSON row identifiers and integer numerators with denominator $10^{13}$. [Inequalities](flow.py) · [Dual certificate](dual.b85) · [Expected output](expected.txt)

From the repository root, run

```sh
python3 -B research/sudoku-private-clues/verify.py --jobs 2
lean research/sudoku-private-clues/PrivateClues.lean
```

The numerical checker uses Python 3.10+ and a C++20 compiler supporting OpenMP and unsigned 128-bit integers. It regenerates the preceding Sudoku catalogues, all local histograms, seven matrix bounds and all five rational certificates. Supply `--work DIRECTORY` to retain the tables and `--work DIRECTORY --replay` to check just the final arithmetic there. The checker also verifies the two-clue inclusion-exclusion kernel on all 16 flag-pair combinations and the expanded quadratic form on a basis and pairwise basis sums. The 160-bit packing limb exceeds the total number of labelled grid–mask pairs, which is at most $6,670,903,752,021,072,936,960\cdot2^{81}$. The six marked moments each fit in an unsigned 64-bit integer since $4\binom{9}{2}\binom{9}{4}^{6}<2^{64}$. A separate scalar implementation enumerates physical band replacements, erasures and row changes, checking all six moment entries for 18 marked profiles and both score and private-given histograms at six native rank cases. The Lean file imports only `Std` and checks the private-clue implication, the shared-destination score and an injective family of alternative completions after erasing several clues. The numerical bound uses the mathematical transfer and finite checker described here. [Independent scalar checks](direct.cpp) · [Verification program](verify.py)

For further optimization, [discover.py](discover.py) reads one saved objective, adds integer slopes around its active local degree constraints and searches with SciPy/HiGHS. It rounds the resulting nonnegative row weights to rationals and checks the resulting value exactly. For example, after retaining the tables, run `python3 research/sudoku-private-clues/discover.py DIRECTORY 30 30 candidate.json`. This optional search can produce different weights from the published certificate.
