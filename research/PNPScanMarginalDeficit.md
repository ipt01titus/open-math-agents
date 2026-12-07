# Searching two three-state scans by their marginal counts

Research note for `ComplexityTheory.P_ne_NP`, 7 December 2026. Let the two explicit read-once scans accept sets $A,B$ of words on the same $m$ bits, possibly in different orders. Each individual cardinality takes polynomial time by propagating counts over its transitions. Put $N=2^m$, $D=N-|A|-|B|$. Let $H$ denote the number of words rejected by both, and $C$ the number accepted by both. Then $H-C=D$.

| Task or promise | Result for explicit width-three scans |
| --- | --- |
| Find a common word or certify none | Deterministic time polynomial in the description length times $1+\max(0,D)$. |
| Same task after computing the $r$ common independent XOR periods of the two individual acceptance sets | The factor becomes $1+\max(0,D/2^r)$. |
| Each marginal density within $2^{-0.9m}$ of one half | Common-word existence remains NP-complete, even with $0\le D\le 2^{m/10}$. |
| Each marginal density exactly one half, with a specified quarter of all words accepted jointly | Exact joint counting is #P-hard under a one-query polynomial-time metric reduction. Membership in #P follows by guessing the word. |
| $0\le D\le m^{\log_2\log_2 m}$ | A deterministic polynomial-time decider on this promise would contradict ETH. This is a conditional claim. |

These conclusions concern the scanner model. They leave the separation of P and NP open.

## A constructive bound in terms of the absolute deficit

Call a word a defect if both scans give the same answer. On any coordinate subcube there is a defect exactly when the first scan is not equivalent to the complement of the second on that subcube. Equivalence of ordered binary decision diagrams in different variable orders is a known polynomial-time operation. See Christoph Meinel and Thorsten Theobald, *Algorithms and Data Structures in VLSI Design*, Corollary 8.12. [Book and authors](https://hpi.de/en/meinel/publications/books/obdds-im-vlsi-design.html) · [Chapter 8](https://book.huihoo.com/pdf/algorithms-and-data-structures-in-vlsi-design/OBDD-Book.pdf#page=149)

Our implementation fixes the external pins and traverses the first scan. For each reachable state at a layer it keeps one representative prefix. If two transitions arrive at the same next state, their second-scan functions on the remaining free physical coordinates must agree. Both restrictions are taken from the same second scan. A synchronous pair of states tests their equality, feeding each run its own pinned values and giving both the same remaining bits. If an edge test fails, the first scan agrees on both prefixes for every common suffix and the second scan differs on some suffix, so complementarity fails. If all edge tests pass, induction on the first-scan prefix lets us replace it by its representative on every suffix. Checking opposite answers at the terminal representatives finishes the test. The test remains polynomial under arbitrary coordinate pins. The Lean theorem `complement_iff_edges` proves both directions of the representative-edge criterion at every finite horizon. Its state type can include the layer.

Run a depth-first traversal of the physical bit positions, pruning a subcube when both scans are complementary throughout it. This enumerates defects with polynomial delay, including the first output and the test for exhaustion. Between two consecutive outputs at most a linear number of prefixes and their rejected siblings are tested. If a defect is accepted by the first scan, both accept it. Otherwise save it as a distinct hole.

If $D\ge0$, at most $D+1$ defects need inspection. Upon collecting $D+1$ holes in a list $L$, the excess $E=|A|+|B|+|L|-N$ becomes positive. For $D<0$ it is already positive with an empty list. Split on any free bit. Computing the two marginals and the number of listed holes in each child gives two excesses summing to $E$. Descend into a positive child until one word remains. At that word the excess can be positive only if both scans accept, as listed holes contribute exactly one and are rejected by both. If enumeration is exhausted earlier and only holes were seen, every other word has opposite answers and the intersection is empty. All integers use $O(m+1)$ bits, and inspecting the list along the final descent costs $O(m(1+\max(0,D)))$ word operations in addition to the marginal computations. Enumerating all defects also gives an exact count in output-sensitive time proportional to $1+H+C$ times a polynomial.

The [previous period algorithm](PNPScanPeriodInterface.md) gives the individual spaces $U,V$ in polynomial time. Compute a binary echelon basis of $U\cap V$ with $r$ pivots. Pin these pivot coordinates to zero. Each orbit of the common translations meets this slice in one word by elimination. Every orbit has size $2^r$, and membership in each scan is constant on it. The deficit on the slice is therefore exactly $D/2^r$, and any common representative is a full witness.

This applies even when period compression alone says little. Take the indicator of a singleton on 64 bits and XOR its output with a 65th bit. The resulting language has exactly half all words and trivial XOR period group. A translation with no selector flip would preserve the singleton, forcing zero translation. Flipping the selector would have to translate a singleton onto its complement, which has different size. Compare such a scan with the complement of the construction for another singleton. Equal singletons give an empty intersection. Distinct singletons give exactly two common words. The marginal test has $D=0$ in both cases.

## Why even exponentially close marginal densities do not suffice

Use the [parsimonious occurrence compiler](scan_unique_isolation.py) on 3-SAT. One scan checks each clause block, the other checks consistency among the occurrences of each variable. Every satisfying assignment corresponds to exactly one common word, with unused variables represented by tautological blocks. Append a gate bit to both scans, requiring it to be zero. With $h$ bits including the gate, the two sizes $a,b$ now satisfy $a+b\le2^h$, and common words still count satisfying assignments.

Add $k\ge1$ pad bits after the gate, the high bit last. On a zero pad keep the old scan answers. If the high bit is one, accept only in scan A. If it is zero and the remaining pad is nonzero, accept only in scan B. A low one overwrites the old answer with the designated constant and a final high one overwrites it with the opposite constant. These rows use two truth states and are appended to the three-state tables. Write $m=h+k$. The two sizes are

$$
 |A'|=2^{m-1}+a,\qquad |B'|=2^{m-1}-2^h+b .
$$

The common words are exactly the original common words with a zero pad. Both densities differ from one half by at most $2^{h-m}$ and the absolute deficit is $2^h-a-b$. Taking $k=9h$ gives the stated promise with a polynomial-size reduction. A word directly certifies simultaneous acceptance. In particular, a very small *fractional* deficit can represent too many exceptional words for the absolute-deficit algorithm.

Under deterministic ETH in its usual positive-exponent formulation, the sparsification lemma allows us to use sparse 3-SAT instances with $n$ variables and $O(n)$ clauses, for which $h=O(n)$. For sufficiently large $h$, let $L$ be the least integer with $L\log_2 L\ge h$, and set $m=2^L$, $k=m-h$. The integer comparison can use $L^L\ge2^h$. Here $L=O(h/\log h)=o(h)$, $m\ge10h$ eventually and the full explicit construction, including bit addresses, takes $2^{o(n)}$ time. Its absolute deficit is at most $2^h\le m^{\log_2\log_2 m}$. A polynomial in the resulting description length would yield a subexponential sparse 3-SAT algorithm. The same contradiction rules out time $(2+D)^{o(1)}\,\mathrm{poly}(|I|)$ on that promise. Bounded $h$ can be decided directly. [Impagliazzo, Paturi and Zane, JCSS (2001)](https://doi.org/10.1006/jcss.2001.1774)

## Exact balance separates the search and counting questions

After the common zero gate above, append a fresh selector $t$. On input $(x,t)$ a scan accepts if its gated Boolean answer XOR $t$ is one. For each $x$ it accepts exactly one $t$, so both new scans are individually balanced. A jointly accepted selector exists precisely when the old answers agree and, when it exists, it is unique. Consequently the new common count is

$$
 C'=C+H=2C+2^h-a-b .
$$

The gated marginals $a,b$ are individually computable. One oracle call for $C'$ therefore recovers the source number of satisfying assignments by subtraction and division by two. Every word with gate one and selector one is jointly accepted, a specified subcube covering one quarter of the new universe. This is a one-query metric reduction. The raw oracle count generally differs from the source count.

## Verification

[Lean module](PNPScanMarginalDeficit.lean) · [Search and transformations](scan_marginal_deficit.py) · [Exhaustive and seeded checks](check_scan_marginal_deficit.py)

The Lean file proves ten theorems on finite cardinalities, the padded and balanced constructions, the guaranteed subcube and the representative-edge equivalence criterion. The polynomial-time analysis, explicit-table implementation and complexity reductions are given above. Run `python3 -B check_scan_marginal_deficit.py` in the research directory, or use the pinned formal-conjectures Lake environment with Lean 4.33.1 to compile the Lean module. Tests cover all pairs of two-bit Boolean functions in both orders independently, 270 seeded scanner pairs on zero to eight bits, five CNF instances, and two 65-bit aperiodic examples. Across the small pairs the test makes 2,588 witness/decision checks and 5,176 complement tests on pinned subcubes.
