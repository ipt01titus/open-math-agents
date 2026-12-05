# Counting minimal Sudoku puzzles with exterior clues

Let $N$ count the labelled 9×9 puzzles with a unique completion for which erasing any given permits a second completion. Each minimal puzzle enters the count with its unique grid.

| Givens | Computer-assisted upper bound | Decrease from the preceding certificate |
|---|---:|---:|
| All clue counts | 94303214242219319815532698401294493885208473 | 15.62459% |
| 23–30 | 7884531841687521783980630709424364174352428 | 0.04661% |
| Exactly 30 | 5996998432983118467791358397471759522859315 | 0.12665% |
| 21–22 | 2557652862227636703034602563030263311083 | 0.00002% |
| 31–50 | 94156616360342082260031419691893061153983735 | 15.74803% |

The preceding global upper bound was 111766227312477423667795165325550538154225588. The new bound is about 2,946,975.45 times the project's upper endpoint. The lower bound remains 2890696996042092281460326400. The proposed interval from $3.0\cdot10^{37}$ to $3.2\cdot10^{37}$ remains open. [Previous upper bound](../sudoku-private-clues/README.md) · [Lower bound](../sudoku-bands/README.md) · [Project statement](https://lefttosolve.com/p/wp-how-many-puzzles-with-exactly-one-solution-are-minimal)

For a fixed designated band, the following are exact counts of pairs consisting of a labelled solution grid and a clue mask. The initial population passes native uniqueness and standalone erasure in that band. The second count also checks every outside clue in the column of each erased given. All 416 band types and all exterior masks are included.

| Total givens | Before exterior clues | After column obstructions | Excluded |
|---:|---:|---:|---:|
| 25 | 1599429533039859203568392126921772407193600 | 1470859804556620721789344654000756606894080 | 8.04% |
| 30 | 49755763420512355660135691120603339786158080 | 38316666126863689798724919472747272976465920 | 22.99% |
| 35 | 340553840712176176785266981704413121505525760 | 184942469294250053512342504896149715261849600 | 45.69% |
| 40 | 543346193285866932247650503375238545255301120 | 166585704631989701720265159624525847701749760 | 69.34% |
| 45 | 200941904930839550479540268865736812509921280 | 26611266060666637360634414635031741739171840 | 86.76% |

At 30 total givens, fixing 9, 10 or 12 givens in the designated band gives rejection rates of 10.08%, 18.07% and 42.43%, respectively. The full table has one row per inside rank and exterior rank, followed by the before and after counts. The digit and signature kernels also improved 979,649 of 4,105,159 box-rank matrix orbits over their previously certified limits, including 47,431 at 30 givens. [Full regional table](exterior-counts.txt)

For the stronger full-band test with a fixed set of 18 exterior givens, the exhaustive counts at 12 inside givens on the pilot grid are as follows.

| Band | Prior candidates | Full exterior test passes | Excluded |
|---|---:|---:|---:|
| 1 | 11,487,813 | 607,772 | 94.71% |
| 2 | 10,441,255 | 329,041 | 96.85% |
| 3 | 11,059,974 | 594,379 | 94.63% |

## The full exterior test for a fixed boundary

Fix a labelled solution grid and all clues outside a selected three-row band. After erasing a given at cell $x$, a minimal puzzle must admit a different digit at $x$. Restrict an alternative completion to the three rows. It fills every row and box, respects the remaining band clues, and avoids the digits already given elsewhere in each physical column. Two cells of the band in the same column already belong to the same box. These conditions describe the full regional test.

For each of the 94,080 unordered row/box layouts, enumerate the possible disagreements with the native grid in each of the nine three-cell row segments. Test every exterior column clue before retaining a segment permutation. The segments of a layout can be filled independently. For each attainable total disagreement support $d$, put $d$ at index $[27]\setminus d$. A downward bitwise-OR transform gives at every mask $m$ the union of the supports of all local alternatives consistent with $m$. In one table lookup per given we can now decide whether any such alternative changes $x$ after its erasure. Enumerate all $2^{27}$ inside masks, first retaining the preceding native uniqueness and standalone erasure filters. A literal cell-by-cell search checks 512 erasures per boundary, 3,072 in all. [Implementation](full_pencil.cpp) · [All six histograms](expected-pencil.txt)

The deterministic example uses the three bands of the grid `534678912672195348198342567859761423426853791713924856961537284287419635345286179`. In each physical column $c=0,\ldots,8$, cyclically list the six rows outside the tested band starting with the following band. Choose exterior row offsets $c$ and $c+2$ modulo six. This gives 18 exterior clues. The second boundary also includes offset $c+4$ and gives 27 exterior clues. Inside-mask counts for a fixed exterior describe a necessary condition for minimality.

## Counting every exterior clue mask for a single-column obstruction

There is a weaker test whose exterior counts can be computed without fixing a grid outside the band. At a given $x$, form the set $S(x)$ of native positions of digits that could replace its digit in the band after erasure, before including exterior clues. These positions are blanks in the same box. A digit native to a blank in the same row can swap with $x$. For other native positions the unordered layout must put their digit into the row of $x$ and preserve every remaining given. The free segment permutations then allow placement at $x$.

A clue is redundant if every possible incoming digit is already given elsewhere in its column. In column $c$ the six digits whose native occurrences lie outside the band are distinct. Thus an exterior clue mask in this column corresponds to a subset of six digits. Each of its three tested cells either gives no restriction, because an option is native to this column within the band, or forbids containing a nonempty subset of those six digits. For each resulting family enumerate all 64 choices. Their counts by exterior size form a polynomial $P_c(z)$. There are exactly 84 distinct polynomials. For one inside mask the coefficient of $z^j$ in $\prod_{c=1}^9P_c(z)$ counts exactly the accepted exteriors of size $j$. Grouping identical nine-polynomial multisets speeds up the sum. All coefficients for one inside mask are at most $\binom{54}{j}$.

The 416 native band types cover all labelled grids. For the weighted sum let $f_{a,i}$ count the fillings of column-pattern class $a$ of native type $i$, and put $h_a=\sum_i f_{a,i}$. If $T_{abc}$ counts the ordered compatible column-pattern triples, type $i$ occurs in the designated band in $\sum_{a,b,c}T_{abc} f_{a,i}h_bh_c$ grids. These weights sum to 6,670,903,752,021,072,936,960. For each type and every inside rank the checker recovers the earlier eligible band population at exterior rank zero and verifies the downward-shadow inequality at each exterior rank. [Column polynomials](boundary.cpp) · [Labelled grid transfer](outer.py)

## Agreement across an intersecting band and stack

The native blank position of the incoming digit must be the same in the horizontal and vertical erasure tests. In the squared Frobenius norm of a fused pair of strip tensors write $M,M'$ for the two copies of the shared box mask and fix $x\in M$. In each strip partition the exterior choices admitted by both copies by their exact candidate set $S$ at $(M,x)$, obtaining counts $v_S$. Dropping the erasure restrictions at $M'$ and retaining only $x$ at $M$ gives the bilinear form with kernel $K_{ST}=[S\cap T\ne\varnothing]$. Average this upper bound over $x\in M$. Ranks three through eight use the exact incoming sets. Other ranks retain the preceding unflagged bound.

A second kernel uses every clue in $M$. Count $e$ clues whose incoming options are confined to their native row and $w$ clues that can take a digit native to a different row in their physical column. In the vertical strip exchange rows and columns. A horizontally row-confined clue requires a vertical straight option at that very clue. Therefore the signatures $(e,w)$ and $(f,v)$ of the two strips must satisfy $e\le v$ and $f\le w$. This supplies a symmetric zero-one kernel on signatures for shared box ranks one through eight. Its validity needs no independence between the erasures.

For either symmetric kernel the certificate supplies a rational symmetric matrix $Q$ with $Q-K$ and $Q+K$ positive definite. The checker uses fraction-free elimination and validates every leading principal minor as an integer. The block matrix with diagonal blocks $Q$ and off-diagonal blocks $K$ is positive semidefinite by its sum/difference decomposition. Hence $|u^TKv|^2\le(u^TQu)(v^TQv)$. Sum over the shared replicas and apply ordinary Cauchy–Schwarz. The set kernel uses coefficients invariant under relabelling blank positions. The signature kernel already ignores labels. The existing strip contraction handles different physical orientations and rounds each local bound upward. On each of the 4,105,159 box-rank matrix orbits take the minimum over the new and preceding valid bounds before aggregating. The 27 independent scalar profile checks cover both kernels. [Digit catalogue](incoming.cpp) · [Box signatures](box_scores.cpp) · [Integer matrix checks](kernels.py) · [Scalar checks](direct.cpp)

## Inclusion counts and global certificate

A true proper mask stays proper when a clue is added. A regional erasure failure at an existing clue also persists. Freeze the other two band ranks, allowing their erasure filters to be required individually. Write $U_k$ for proper masks in this family, $F_k$ for those passing the varying band's filter, and $Y_k$ for minimal masks. Every locally unique rejected endpoint has $r$ locally unique one-clue predecessors that pass the varying filter and $j$ that fail it. A passing endpoint has only passing predecessors; their number is its local deletion degree $d$. For nonnegative integer weights $A,B$ the total outgoing edge weight from true proper sources at rank $k-1$ is
$$
(28-k)\left[A F_{k-1}+B(U_{k-1}-F_{k-1})\right].
$$
Passing targets can receive at most $Ad$, and rejected targets at most $Ar+Bj$. Minimal targets receive zero. At thresholds $t,u$ the resulting upper bound is
$$
t(F_k-Y_k)+u(U_k-F_k)+\sum_{\rm pass}(Ad-t)_++\sum_{\rm fail}(Ar+Bj-u)_+ .
$$
The last two sums can use all locally eligible endpoints in the frozen classes. For all 416 band types the checker matches the total number of incoming passing-to-rejected edges against the previously enumerated outgoing losses. [Counts](return_edges.cpp) · [Inequalities](edges.py)

The directional score of a clue is 2 when it is confined to its native row, 0 when a straight incoming option exists, and 1 otherwise. A genuine incoming position guarantees that horizontal and vertical scores sum to at most 2. The checker uses both directional score histograms and their transposition, including thresholds that depend on the three band ranks. The digit-mask supply test also bounds the population of each ordered triple of band ranks. For a selected union of boxes, the sum of incoming-digit capacities there must cover all its givens. The implementation counts nine ordered hole masks by a three-rank polynomial and the supply-minus-demand coordinate. It uses four box subsets, the full board, one band, two bands, and a $2\times2$ square of boxes. Supply coordinates are shifted by six per digit so that truncating at total 54 removes only states that already meet the threshold. Each coefficient fits in its 82-bit packing limb because there are only $2^{81}$ whole-board masks. We also use the published dense-layer results excluding 48 and more clues and bounding the 47-clue layer. [Scores](score.cpp) · [Digit-supply enumeration](digits.py) · [Dense-layer certificates](../sudoku-dense-cycles/layer47.md)

For a fixed inside rank the exterior test defines a down-set. Write $b_j$ for its raw labelled size at exterior rank $j$ divided by $\binom{54}{j}$. In a random exterior chain the mass that leaves the down-set between ranks $l,h$ is exactly $b_l-b_h$. Each chain contains at most one globally minimal puzzle. If one occurs and the endpoint remains in the down-set, the endpoint is proper. At a proper endpoint all earlier minimal masks contain the endpoint's private givens. This gives the weighted antichain inequalities implemented in the checker. They remain valid when the endpoint budget is replaced by any preceding proper-mask upper bound. [Exterior inequalities](outer.py)

All final dual arithmetic is rational. The Lean file proves the shared incoming witness, the exterior column obstruction, the straight-option implication, the injection on counted clues, and persistence of a witness when more clues are erased. The numerical certificate is a separate finite computation. [Lean lemmas](ExteriorClues.lean) · [Exact verifier](verify.py)

## Reproduction

From the repository root, run the following commands. The first command rebuilds the preceding tables as well. A C++20 compiler supporting OpenMP and unsigned 128-bit integers is required. The numerical verification uses the Python standard library. The dense-layer bounds used as inputs have independent reproduction instructions in the linked preceding work.

```sh
python3 -B research/sudoku-exterior-clues/verify.py --work /tmp/sudoku-exterior --jobs 4
mkdir -p /tmp/sudoku-exterior-lean
lean -o /tmp/sudoku-exterior-lean/PrivateClues.olean research/sudoku-private-clues/PrivateClues.lean
LEAN_PATH=/tmp/sudoku-exterior-lean lean research/sudoku-exterior-clues/ExteriorClues.lean
```

With a previously regenerated private-clue certificate, pass its directory as `--previous DIRECTORY` and use a separate work directory. To repeat only the final rational evaluation, use `--work DIRECTORY --replay`.
