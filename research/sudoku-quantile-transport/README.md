# Deterministic upper bounds for minimal labelled Sudoku puzzles

The certified global upper bound is **14,864,972,425,901,116,371,066,235,692,467,680,222,656,885**. The previously released bound was 14,936,070,522,875,862,571,911,622,958,928,679,733,081,954. This lowers the upper bound by 0.476016%. For the inclusive range of 26–40 givens the upper bound is **14,845,029,523,721,573,746,354,685,027,241,086,082,417,563**. Re-optimizing on the preceding tables for that same interval gave 14,916,125,240,786,035,156,919,145,457,430,247,876,253,382.

A puzzle counted here has a unique completion and loses uniqueness whenever any given is removed. Cell coordinates and digits are labelled. The count is over puzzles, each paired with its sole completed grid. The project asks for both ends of a much narrower interval, from 30 × 10³⁶ to 32 × 10³⁶. The computations below give upper bounds. They use no random samples.

## Accounting for both exterior bands

Fix a completed top band A and a locally eligible mask of r clues in it. The predecessor certificate identifies f digit–column tokens outside A that must be blank in every minimal extension of that particular mask. The remaining bands B and C split these tokens. For each of the 60,713 ordered triples of column-pattern classes, the earlier finite enumeration supplies n allocations and bounds U(t), D(t) on how many send respectively at least t or at most t of the tokens into B.

Sort the n actual values T in increasing order and number them from 1. If D(t) is below k, position k has T greater than t. If n − U(t) is at least k, position k has T smaller than t. Cut the sorted list at every integer D(t) and n − U(t), including 0 and n. On any resulting positions (a,b], let l be the greatest lower bound obtained at a+1, and h the smallest upper bound at b. For an arbitrary nonnegative cost W(T), the contribution of the block is at most (b−a) times the maximum of W(t) over l ≤ t ≤ h. This works even for nonmonotone costs. The cut points and all maxima are integral.

For a split t the available domains have sizes x = 27−t and y = 27−f+t. For a native class b, let P_b(x,i) sum the local trade-hitting caps at rank i over its row fillings. Let E_b(x,i,s) sum the smaller of the literal eligibility and outside-blocker caps when s external clues are fixed. At exterior rank j, use the following two costs.

```text
proper    W(t) = Σ_{i+k=j} P_b(x,i) P_c(y,k)
eligible  W(t) = Σ_{i+k=j} min(E_b(x,i,r) E_c(y,k,r+i),
                                 E_b(x,i,r+k) E_c(y,k,r))
```

The two factors in the second line correspond to choosing B first or C first. For either order the cap for the second band applies to every admissible first choice. Summing the block charges counts the allocations with their actual population ceiling before any multiplication by the frozen-mask counts.

The ordered pair of exterior classes is then split into eight groups. The partition uses the full-domain proper density at exterior rank 16 and eligible density at rank 21. These ranks select a reproducible partition. Validity only requires that it be exhaustive and disjoint. Each group has a known completed-grid multiplicity for each native class of A. The 111 integer moments reconstructed by the preceding certificate give the number of frozen masks by native class in every fine profile. They can be used in each exterior group because an allocation and its two numbers of row fillings are fixed independently of which clues in A were selected. We apply physical counts and the proper and eligible caps to each group before averaging. We also retain the independently valid pooled bounds.

There are 45,359 fine profiles with 110 stored bounds each. The order-statistic calculation tightens 1,035,533 entries of the released table. The eight-group calculation then tightens 277,795 entries of the intermediate table. Some entries improve in both operations.

## Proper supersets and ranks in the third band

For a frozen exterior domain of d = 54−f cells, write m_j for the number of actual minimal extensions of rank j. In a uniform permutation of that domain a particular j-set is the prefix with probability 1/C(d,j). The events of hitting distinct minimal sets on one chain are disjoint. For each k ≥ j, every k-prefix reached after a hit is proper. Add back any h−k of the f compulsory blanks. The endpoints for different restored subsets are distinct. Hence the number of proper rank-h endpoints is at least

```text
Σ_j [m_j / C(d,j)] Σ_{k=max(j,h−f)}^{min(d,h)} C(d,k) C(f,h−k).
```

We use this lower payment for a common nonnegative endpoint price. The implementation converts to the normal-chain coordinates of the predecessor and rounds the payment down. The local program checks that each profile's normalized layer density is nonincreasing before using the same reasoning for earlier hits together.

For policies leaving only the last band free, track how many proper subsets have already been reached at each rank. If a family has s proper j-sets, its upper shadow has at least K(s) members at j+1, as given by Kruskal–Katona on complements. New minimal hits at rank j+1 are disjoint from that shadow. A possible state with m new hits therefore has at least K(s)+m reached sets. A fixed endpoint price pays for the supersets obtained by adding any of the excluded positions.

The rank program uses integer intervals for reached counts. Given a previous interval with lower endpoint l, a real transition with m hits is represented at K(l)+m. This has the same reward and pays no more in nonnegative endpoint fees than the actual transition. For each next interval the reward minus the fee is affine in the modelled count, so its maximum is attained at one of the two ends of the feasible range. We take the smaller of this dynamic-programming upper bound and the preceding analytic bound. Exhaustive small-cube controls test 4,728 combinations of physical antichains, prices, caps and intervals. Another 3,435 tests check Boolean endpoint payments, and 3,858 check order-statistic charges.

Full-grid inequalities combine local rank rewards, endpoint payments and symmetry constraints. Candidate policies include joint prices obtained from ranks that were active in earlier global duals. Discovery may use floating-point linear programming. Verification evaluates the saved nonnegative rational prices twice, once with fractions and once with common integer denominators. Unpaid positive objective coefficients are covered using the independently certified variable caps. Four Lean helper results verify steps of the argument. The full numerical computation is outside Lean.

## Reproduce the bounds

Download and extract the [preceding certificate](https://github.com/ipt01titus/open-math-agents/releases/download/sudoku-faktor-100-20261205/Sudoku-Faktor-100-Kettenzertifikat.zip) into a directory named `parent`. Its ZIP SHA-256 is `e3e6aca096b664c1edd5b7b9922a8d15cdf25cc2af3bc9c1292e6afe9d2c043e`. Run from the directory containing this README. The path passed as `../parent` must contain the directories `research` and `Pruefdaten`. Use Python 3.11 or later with assertions enabled, NumPy, and a C++20 compiler supporting OpenMP and unsigned 128-bit integers. The verifier uses the frozen price lists and does not require SciPy.

```sh
OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 python3 -B rebuild.py ../parent ../work
lean QuantileTransport.lean
```

The downloadable supplement also contains the final tables for a shorter replay.

```sh
python3 -B rebuild.py ../parent ../work-quick --quick
```

The full command regenerates both tables from the parent, checks their SHA-256 digests, and replays both intervals. The public source tree contains the programs, policy lists and rational duals required for that full command. The source also reproduces a negative result. Intersecting both one-sided third-band tail counts separately within the native class gives exactly the same 500,192 entries as the preceding release.

[Left to Solve problem](https://lefttosolve.com/p/wp-how-many-puzzles-with-exactly-one-solution-are-minimal) · [Kruskal–Katona and colex initial segments](https://kam.mff.cuni.cz/~tyomkyn/teaching/EC_2025/EC_Lecture3.pdf)
