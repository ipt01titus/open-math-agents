# A coset bound and successive removal of five-state coordinates

14 December 2026 · @ipt01titus · [Earlier argument, Section 5](PNPNandOrderedProducts.md) · [Three-state result with arbitrary orders](PNPNandFreeOrder.md)

The [Lean proof](PNPNandFivePeeling.lean) checks the subgroup and colour bounds, the application to the full five-state group and the NAND consequence. The more precise count of visited cosets, the limitation for solvable subgroups and Sections 2–3 are additional arguments on paper. We use a **common order**, as in the earlier note. Its object is an ordered identity subproduct, which means retaining a nonempty subsequence of a list and multiplying in its original order. The retained positions need not be consecutive. Applied to normalized changes on one path, such a subproduct gives a second input with the same observations.

## 1. Counting visits to a coset

Write $D(G)$ for the least length that forces an ordered identity subproduct in $G$. For any subgroup $H\le G$ of a finite group,

$$
D(G)\le [G:H]D(H).
$$

In fact every left coset of $H$ contains at most $D(H)$ prefix products of a list without an ordered identity subproduct, counting multiplicities and the empty prefix. To see this, write $p_i=g_1\cdots g_i$. If $p_{i_0},\ldots,p_{i_a}$ lie in the same coset at strictly increasing times with $a=D(H)$, the $a$ consecutive block products $p_{i_{j-1}}^{-1}p_{i_j}$ belong to $H$. Select an ordered identity subproduct of these blocks. Concatenating the selected blocks contradicts the assumption. No normality is required.

Use the stabilizer of one point in each coordinate of $S_5^d$. Its index is $5^d$ and it is isomorphic to $S_4^d$. The [Lean bound for four states](PNPNandOrderedProducts.lean) therefore implies

$$
\boxed{D(S_5^d)\le5^d(d+1)(2d+1)^2.}
$$

More precisely, for **every** reference tuple $\omega$ the prefix tuples $p_i\omega$ must visit at least $(m+1)/D_4(d)$ distinct values if a length-$m$ list avoids an ordered identity subproduct. Here $D_4(d)=(d+1)(2d+1)^2$. This yields a polynomial threshold if the orbit size is polynomial in $d$.

The factor $5^d$ cannot be reduced by merely choosing a different solvable subgroup in this single application. By the classification in the earlier note, a solvable subgroup of $S_5$ has at most 24 elements. Any solvable subgroup of $S_5^d$ embeds into the product of its projections and has size at most $24^d$. This limits the method, without asserting a lower bound of $5^d$ on the true constant.

**Implication for the NAND cut.** In the notation of [the earlier protocol](PNPNandOrderedProducts.md), the threshold $\Delta=(d+1)(2d+1)^2\,5^d$ is valid for every list in $S_5^d$. The lemma `OrderedScan.adaptiveSymFiveBound` gives $2^r<\Delta+t$ for a correct scanner when $n\ge10^6$, $2r\le n$, the complete state at the indicated cut is obtainable by $d$ adaptive full five-state permutation queries in common order, and at most $t$ individual bit probes are used. The conclusion now includes all 120 permutations. Its exponential dependence on $d$ means that the inequality by itself cannot exclude every polynomial query budget in $n$. The formal lemma `orbitFive` allows any number of colours that determine the image of the reference tuple under a faithful action.

## 2. Removing coordinates successively

The earlier interval test asked each simple factor to be independently generated against all other factors on many disjoint intervals. Here each factor only has to separate from the coordinates still remaining when it is processed.

Consider a list in $S_5^d$, $d\ge1$. Choose an ordering $i_1,\ldots,i_p$ of distinct coordinates to remove. Let $U$ be the other $u=d-p$ coordinates. In the final quotient retain the signs of the removed coordinates and the entire permutations on $U$. Use any known ordered threshold $B$ for this quotient image. In particular, the coset bound and the elementary abelian sign bound give

$$
B=(p+1)5^uD_4(u).
$$

If all remaining projections are solvable, a polynomial value of $B$ suffices by the product of the bounds in [the earlier classification](PNPNandOrderedProducts.md). More generally only the remaining non-solvable coordinates need the exponential factor after grouping the solvable ones. The case $p=0$ is simply the length test $m\ge B$.

For $p>0$ put

$$
v=7d,\qquad L=16\cdot14400\,d^2,\qquad K=4vL^2(2+B+5d).
$$

**Sufficient condition.** At stage $r$ suppose there are $pK$ pairwise disjoint contiguous intervals in the original list, each satisfying the following.

* The group generated on this interval projects onto a group containing $A_5$ at $i_r$.
* For each $j$ outside $\{i_1,\ldots,i_r\}$ the pair projection onto $(i_r,j)$ contains $A_5\times\{1\}$.

The lists of intervals may differ with $r$. No separation from $i_1,\ldots,i_{r-1}$ is needed. Under these hypotheses there exists a nonempty ordered identity subproduct.

**Proof.** Select $K$ blocks for every stage, globally disjoint, by taking earliest finishing intervals from lists still below quota. A selected interval erases at most one interval from each remaining list because every intersecting candidate contains the selected right endpoint. Within each block keep a generating subset in order, adjoining a letter when outside the group generated so far. Each inclusion at least doubles the order, so the number kept per block is at most $v$.

In a block for $i_r$ and for every $a\in A_5$, there is a group word of length at most $L$ with value $a$ at $i_r$, identity on all later and unremoved coordinates, and **even** values at earlier coordinates. For each protected coordinate take a shortest word on its pair projection, of size at most $120^2$. If none need protection, use the single projection. A balanced tree of commutators gives arbitrary prescribed values at $i_r$ while fixing the union of the child protection sets. Every element of $A_5$ is a commutator of elements in $A_5$, as [checked by enumeration](check_ordered_five.py). Use at most $4\cdot14400\,d^2$ letters so far by padding the tree with duplicate leaves. Take one more commutator of two such words with prescribed values giving $a$. This forces every earlier coordinate to have even sign and accounts for the extra factor four. Inverses and repetitions here are only witnesses for a norm bound.

Let $P_i$ denote averaging by right multiplication over the copy of $A_5$ in coordinate $i$ on the counting-measure Hilbert space of $S_5^d$. These commuting orthogonal projections commute with all right translations. Decompose the orthogonal complement of the range of $P=\prod_{r=1}^p P_{i_r}$ into

$$
V_r=\operatorname{im}(P_{i_1}\cdots P_{i_{r-1}})\cap\ker P_{i_r}.
$$

This is an orthogonal decomposition by the first failing projection. Every $V_r$ is invariant under all right translations. On $V_r$ the earlier even coordinates of the short words act trivially. This is exactly where the relaxed condition enters.

Independently retain each kept letter with probability one half and preserve list order. The operator for one letter is $T_g=(I+R_g)/2$. On $V_r$, some step generator of an $i_r$ block moves any given vector $w$ by at least $\sqrt{2}\|w\|/L$, since the average squared displacement by the supported $A_5$ is $2\|w\|^2$. For successive vectors $w_j=T_{g_j}w_{j-1}$ the total loss of squared norm is $\Delta=\sum_j\|w_j-w_{j-1}\|^2$. The generator displacement on the initial vector is at most $2\sqrt{v\Delta}$ by the triangle and Cauchy–Schwarz inequalities. This gives contraction at most $\exp(-1/(4vL^2))$ on that block. The $K$ blocks contract $V_r$ by at least that many factors, while the other steps have norm at most one.

Starting at the point mass at identity, the projected contribution at identity equals the quotient return probability divided by $60^p$. The latter probability, before division, is at least $2^{1-B}$ by the ordered fibre bound in the earlier note, applied to skip or retain in the quotient. Orthogonality controls the total remainder by $\exp(-K/(4vL^2))$. Thus return probability is at least

$$
2^{1-B}60^{-p}-\exp(-K/(4vL^2))>2^{-K}.
$$

Every chosen block keeps at least one letter. The empty selection therefore has probability at most $2^{-K}$. This proves the conclusion.

## 3. A strict improvement and a limit

For $d\ge2$, concatenate phases $j=1,\ldots,d$. Phase $j$ repeats a generating pair of $A_5$ diagonally on the first $j$ coordinates, fixing the rest. Use $dK$ copies of the pair per phase with $p=d$ and $B=d+1$. The phases generate the full product together, by cancelling adjacent diagonal actions. There are no permanently duplicated coordinates.

Stage $j$ can use its own phase once coordinates $1,\ldots,j-1$ are removed. In contrast, an interval separating $j>1$ from $j-1$ must cross the boundary between phases $j-1$ and $j$. At most one disjoint interval can do so. This family distinguishes the two criteria.

For a limitation, list all binary words in lexicographic order and interpret each bit as one of two fixed generators of $A_5$. Any coordinate near the start has too few changes to supply many disjoint generating intervals. This shows why successive removal of every coordinate is an additional hypothesis. It is not a product-one-free example. The unrestricted polynomial threshold and the general deterministic NAND recognition problem remain open.

## Verification

Use the [same configured checkout as the three-state theorem](PNPNandFreeOrder.md), with `RESEARCH` exported and the two dependencies `PNPNandCollisionErrors` and `PNPNandOrderedProducts` compiled. Then run

```bash
lake env bash -ec '
  cd "$RESEARCH"
  export LEAN_PATH=".:$LEAN_PATH"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o PNPNandFivePeeling.olean PNPNandFivePeeling.lean
  leanchecker -v PNPNandFivePeeling
'
```
