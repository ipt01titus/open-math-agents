# Which three-state transitions make joint acceptance hard?

Two explicit deterministic programs read the same Boolean word, each reading every coordinate once in its own order. A layer supplies one state transition for bit zero and another for bit one. The question is whether any word makes both programs accept. This continues the [width-three reduction](./PNPClockCertificates.md). Write $m$ for the word length, $N$ for the length of the explicit instance, and $p$ for the number of layers in the first program where at least one transition has exactly two distinct outputs. The first program has three states.

| Assumptions | Consequence |
| --- | --- |
| $p=0$, second program of arbitrary explicit width | Deterministic polynomial-time decision and witness extraction. |
| Fixed $p$, second program of arbitrary explicit width | A deterministic algorithm takes $6^p(m+2)^{O(p+1)}\operatorname{poly}(N)$ time. |
| Variable $p$, both programs have width three | W[1]-hard parameterized by $p$. Under ETH there is no $f(p)N^{o(p/\log(p+2))}$ algorithm for any computable $f$. |
| One fixed program accepts a conjunction of $d$ disjoint binary OR clauses | Every exact sum of products separating the two sides of the clauses has at least $2^d$ terms over any field. |

The algorithms, reductions and parameter bounds below concern this explicit decision problem. Whether P differs from NP remains open. No priority claim is made.

## A polynomial-time procedure when the first program has no rank-two columns

Identify its states with the field of three elements. A map on these states takes the form $z\mapsto az+b$ exactly when it is constant or a permutation. There are three constants and six permutations. The remaining eighteen maps each have two distinct outputs. This test is invariant under relabeling states.

In scanning order, the affine updates give

$$
 z_m=z_0\prod_{i=1}^{m}a_i+
       \sum_{j=1}^{m} b_j\prod_{i=j+1}^{m}a_i.
$$

Each coefficient $a_i,b_i$ is a function of its own Boolean input bit. Thus the final state is a sum of $m+1$ products of unary functions. The acceptance indicator is a polynomial of degree at most two in the final state by interpolation over the three field elements. Its expansion has at most $T=1+(m+1)+(m+1)^2$ terms. Repeated factors for one coordinate can be multiplied together. All terms can now be read in any order, including the second scan's order.

For every state of the second scan, maintain a basis of reachable prefix-weight vectors in the $T$-dimensional space over the field of three elements. The starting vector consists of the term coefficients. Reading one bit applies a diagonal linear map to each vector and sends it to the indicated successor state. The span at a successor is the sum of incoming image spaces. At an accepting terminal state, some actual word has nonzero indicator exactly when summing vector coordinates is nonzero on at least one basis vector. Keep the original reached vectors selected for independence, along with their prefix witnesses. Use reduced echelon rows only to test linear dependence. One nonzero basis test then supplies an actual word. Counting all words modulo three could cancel positive answers, which the span test avoids.

There are at most $wT$ live basis vectors if the second scan has width $w$. Standard elimination takes $O((m+1)w(T+1)^3)$ field operations, in addition to polynomial term construction and witness bookkeeping. This is the explicit-input linear algebra approach to identity testing for read-once oblivious algebraic branching programs. [Raz and Shpilka](https://collaborate.princeton.edu/en/publications/deterministic-polynomial-identity-testing-in-non-commutative-mode/)

For a first scan with $p$ exceptional layers, try the six possibilities for the incoming state and bit at each such layer. This fixes the outgoing states and splits the computation into $p+1$ affine segments. Require that each segment ends in the next guessed state, and that the last ends in the accepting set. Multiply their indicator expansions and the unary constraints on the exceptional input bits, and use the same span test. There are at most $T^{p+1}$ product terms per branch. Conversely, an accepting word determines a successful branch. This proves the claimed upper bound and covers adjacent exceptional layers and empty segments.

## A single kind of irreversible transition restores NP-hardness

Number states dead $0$, pending $1$, satisfied $2$. Use only the identity, the cycle $c=(1,2,0)$, and the merge $r=(0,2,2)$, written as triples of output values. For each literal occurrence, the column for the satisfying bit applies $r$; the other column is the identity. After each clause insert three unconditional columns $c,r,c$. Together they map $0,1,2$ to $0,0,1$. This carries a successful clause into the next and permanently records a failed clause. The second width-three program groups occurrences by variable and checks copy equality. It ignores the fresh clause-boundary bits. Empty clauses and an empty formula have the expected outcomes. The construction is polynomial and a word is directly checkable, giving NP-completeness.

More generally, suppose all permutations are available in the first program. Any fixed rank-two map $h$ can be used in place of $r$, because $r=vh u$ for suitable permutations $u,v$ in function-composition order. To realize the conditional pair $(\mathrm{id},r)$, use unconditional $u$, then choose $v^{-1}u^{-1}$ or $h$ according to the bit, then unconditional $v$. The unconditional layers consume fresh bits ignored on the other side. Thus the classification is exact for any allowed collection containing all permutations.

## Why the number of exceptional layers matters for every algorithm

Use Partitioned Subgraph Isomorphism. For each pattern vertex, choose one host vertex of its color. For each pattern edge, choose one allowed host edge between the corresponding colors. A solution exists exactly when every selected edge has the selected endpoints. The host color classes are disjoint, ensuring injectivity. A complete pattern gives Multicolored Clique. An arbitrary pattern with $e$ edges needs only $4e$ scalar comparisons, two per endpoint, to express these equalities.

**Selecting an option in the second scan.** List the options in each group in a fixed order. Encode the index of the selected option as a sequence of zeros followed by a nonempty sequence of ones. For each option there is an anchor bit and as many copies as the comparison tests request. Read the anchor followed by all copies. Three states suffice, namely before the first one, at or after the first one, and dead. An anchor may switch from zero to one. Each copy must equal the current anchor. A group boundary requires that a one has appeared and resets a successful group to the starting state. An empty group is infeasible.

**Testing one inequality in the first scan.** For a test of left key at most right key, sort all options from the two groups by their projected numerical keys, breaking equal keys with the left group first. For option $j$, read copies of its predecessor's threshold bit and its own bit in sequence. For the first option the omitted predecessor is zero. Each one applies the same transposition, and two applications cancel. Exactly the chosen option contributes a transposition, no matter how key order differs from option order. Use the swap of states 0 and 1 on the left and the swap of states 1 and 2 on the right. All other updates in the comparison are permutations.

Exactly one swap of each kind survives. Apply the unconditional rank-two map $d=(1,0,0)$ at the end of the comparison. If the left marker came first, this restores each of the two boundary states $0,1$ to itself. If the right came first, both boundary states go to $0$. Starting at $1$, exactly the valid comparisons preserve acceptance. The other scan ignores each delimiter bit. All the exceptional layers of the first program use the very same map for both bit values. Every coordinate occurs once in each program, with identity updates for private anchors and group boundaries on the other side.

One group per pattern vertex and one per pattern edge suffice. The construction has size polynomial in the explicitly given graph, uses two width-three scans, and has exactly $p=4e$. Multicolored Clique gives W[1]-hardness. A sharper bound uses a cubic pattern with $k$ vertices. Here $p=6k$. The published ETH lower bound for Partitioned Subgraph Isomorphism rules out time $f(k)n^{o(k/\log k)}$ even for cubic bipartite patterns. Since the explicit scan input has size polynomial in the host size and $k$, a scan algorithm running in $f(p)N^{o(p/\log(p+2))}$ would contradict that bound. The lower bound is conditional on ETH; W[1]-hardness itself follows from the reduction. [Amiri, Kreutzer, Marx and Rabinovich, Theorem 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.7/LIPIcs.MFCS.2016.7.pdf) and [STACS 2024, cubic-pattern hardness theorem](https://drops.dagstuhl.de/storage/00lipics/lipics-vol289-stacs2024/LIPIcs.STACS.2024.47/LIPIcs.STACS.2024.47.pdf)

## An unconditional limit of the expansion method

Take $d$ clauses $x_i\lor y_i$ with disjoint variables. Let $S$ index zero positions among the $x_i$, and $U$ the one positions among the $y_i$. The acceptance matrix across this cut is $1[S\subseteq U]$. Its rows are independent over any field. Indeed, if the sum of coefficients over all subsets of every $U$ is zero, induction under strict inclusion gives a zero coefficient for every $U$. Every separable product contributes a matrix of rank at most one, so at least $2^d$ terms are necessary. These particular formulas have immediate satisfying assignments. The bound explains exactly which algebraic representation fails to extend to unrestricted programs.

## Verification and reproduction

All Lean files use the project's Lean 4.33.1 toolchain. Compile PNPScanAffine and PNPScanSpan before PNPScanAffineJoint; the other three files import Mathlib directly.

| File | Checked assertion |
| --- | --- |
| PNPScanAffine.lean | Classification of affine columns, exact expansion, interpolation and term count. |
| PNPScanSpan.lean | Propagation of reachable spans and equivalence of a nonzero test to a real path. |
| PNPScanAffineJoint.lean | End-to-end equivalence between the span test and an actual jointly accepted word for every permutation of the second scan order. |
| PNPScanMerge.lean | Clause formula, boundary map and relabeling of every rank-two primitive. |
| PNPScanSubsetRank.lean | The unconditional $2^d$ lower bound for a separated expansion. |
| PNPScanThreshold.lean | Unique active threshold marker, cancellation, acceptance of each ordering, copy consistency, valid anchor words and endpoint equalities. |

Run `python3 check_scan_affine.py` and `python3 check_scan_merge_clique.py` in this directory. The checks include 880 random affine-program pairs against exhaustive search, 264 additional pairs with up to three exceptional layers, and 613 CNFs. For the parameterized reduction they compare the transition tables with direct graph search on 4,419 graphs, 45,061 group selections, and 314,487 additional words. The graph compiler, its size analysis, the full complexity reductions and their ETH consequences are justified above. The Lean files formalize the indicated algebraic and gadget statements. The official P versus NP target still lacks a proof.
