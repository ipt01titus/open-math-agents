# Common witnesses under parity constraints and the width-four boundary

Research note for `ComplexityTheory.P_ne_NP`. An explicit deterministic scanner reads each of the same $m$ physical bits exactly once, in its own order. An individual scanner is *quarter-dense of order* $t$ if its acceptance probability stays $1/4$ under every assignment to any set of at most $t$ coordinates. We take $t$ to be the greatest such order for each scanner. With two distinct orders, the question is whether their languages contain a common word.

| Promise | Decision and witness search | Exact intersection count |
| --- | --- | --- |
| Two quarter-dense scans of arbitrary explicit widths whose accepted union lies in an affine hyperplane | Deterministic polynomial time, including finding the plane | #P-hard even on a subclass of width at most 24 at maximum immunity |
| Two width-four scans with $m=2t+1$ | NP-complete decision | #P-hard by one oracle call |
| Two width-four scans with $(t+1)/m$ at least any fixed positive constant below $2/3$ | NP-complete decision | Same reduction |
| Three width-at-most-24 scans at $t+1=2m/3$ | NP-complete decision, even with a fixed-form third scan | #P-hard by one oracle call |

Hardness statements for restricted inputs are promise statements. Certificates for yes instances are ordinary words; the reductions always meet the promise. The exact endpoint for the decision problem with **two arbitrary scans** is left open by these constructions.

## 1. A polynomial search with no bound on the immunity gap

Let $A,B$ be the accepted sets, each of size $2^{m-2}$. Suppose $A\cup B$ lies in some binary affine hyperplane $H$. Then $|A|+|B|=|H|$, so $A\cap B$ is empty exactly when $B=H\setminus A$. The latter language has a scanner in the order of $A$. Track its state and the parity of the defining coordinates of $H$. The equality test for deterministic ordered binary decision diagrams works in different orders. The implementation reuses the residual comparison from the [marginal deficit note](PNPScanMarginalDeficit.md) and handles layer-dependent widths. The result above uses the zero deficit *inside the detected hyperplane*. [Meinel and Theobald, chapter 8](https://hpi.de/en/meinel/publications/books/obdds-im-vlsi-design.html)

**Detecting the plane.** For every reachable state store a binary linear basis of the vectors $(x,1)$ for all prefixes reaching it, extending unread bits by zero. Traversing bit $b$ at physical coordinate $i$ applies the linear map $(x,s)\mapsto(x+bs e_i,s)$. Take the span of the incoming images at each next state. Join the two final accepting spans and find their common orthogonal complement by elimination. A nonzero normal gives the required equation since each set is nonempty. A full span certifies that no plane exists. All bases have at most $m+1$ vectors.

**Recovering a witness.** At a prefix cylinder $D$ define $e(D)=|A\cap D|+|B\cap D|-|H\cap D|$. All three counts take polynomial time. Start with excess zero and a failed partition test. A positive child excess guarantees a joint word; follow that child. If neither child is positive, both excesses are zero since their sum is nonnegative. A child fails the restricted partition test exactly when it contains a joint word at zero excess: uncovered points and doubly covered points then have the same cardinality. At least one child fails. After $m$ such choices the resulting word is a witness.

For the partition test, keep one representative prefix per state of the first scanner. When two prefixes merge, compare the restrictions of the second scanner on those two prefixes. Both restrictions follow the same second order, so a synchronous product computes their equivalence. Induction over first-scanner prefixes, followed by a final-output check, proves the criterion. The computation uses polynomially many state pairs and counts of at most $m+1$ bits. [Implementation](scan_common_hyperplane.py)

**Implication for the previous witness budgets.** On yes instances of this subclass the uniform search program has constant length and polynomial running time, so the normalized logarithmic witness budget stays bounded for the prior width-three encoding. The [cubic benchmark family](PNPScanCubicQuotient.md) escapes this test for every nonempty core. With the two one-bit selectors its individual accepted words are $(x,1-a(x),0)$ and $(x,0,1-b(x))$, with ordinary zero-one core indicators $a,b$. A common affine equation would require $\ell(x)=\alpha(1-a(x))=\beta(1-b(x))$ over the binary field for some affine $\ell$. For $r$ rows the individual core densities are $(3/8)^r$ and $(1/4)^r$, respectively. Each is nonzero, nonconstant and different from one half, ruling out affine $a,b$. Thus $\alpha=\beta=0$ and $\ell$ vanishes identically. This proves full affine hull regardless of satisfiability. It supplies no lower bound on the budgets of this remaining family.

## 2. Four states already retain SAT at zero gap

Start with two width-three scans on $h\ge1$ coordinates, obtained by the [parsimonious clause/consistency encoding](PNPScanUniqueIsolation.md) of 3-SAT. Write $a(x),b(x)$ for their Boolean answers. Append three blocks of $L\ge1$ bits with respective parities $p,q,r$. Their two-bit syndrome is $S=(p+r,q+r)$ with addition modulo two. Scanner A requests syndrome 00 for acceptance of its core and 10 for rejection. Scanner B requests 00 or 01 instead. A scanner can initialize the two-bit register from its core state on the first tail transition, XOR the column for each one read and finally accept only register zero. Width four suffices.

The requests coincide precisely when both cores accept. Every syndrome has $2^{3L-2}$ tail preimages. Thus the joint count is $2^{3L-2}$ times the source count. After pinning at most $2L-1$ raw bits there are free coordinates in at least two of the three tail types. They span the two-bit space. Consequently the syndrome remains uniform conditional even on the full core. Conversely, the second syndrome bit must always vanish for A, and the first must always vanish for B. Each of these parities involves exactly $2L$ coordinates; fixing them to an odd parity forces rejection. Both scanners have **exact** order $t=2L-1$.

Taking $L=h+1$ yields $m=h+3L=4h+3=2t+1$, hence $d=m-2t-1=0$. This locates the width dependence of the [width-three polynomial algorithm](PNPScanLogarithmicGap.md). More generally, for any fixed $0<\rho<2/3$ choosing integer $L\ge\max(1,\rho h/(2-3\rho))$ gives $(t+1)/m\ge\rho$ with linear size overhead for fixed $\rho$. The general density bound $t+1\le 2m/3$ follows from Potapov's inequality. For this construction the exact slack $2m-3(t+1)=2h$ stays positive. [Potapov, correlation immunity and perfect two-colorings](https://arxiv.org/abs/1101.3627)

## 3. Exact saturation separates counting from decision on one explicit family

Let $n=h+1$, with $n$ triples of physical bits $(a_i,b_i,c_i)$, and put $u_i=a_i+c_i$, $v_i=b_i+c_i$. For any core acceptance bit $g(u_1,\ldots,u_h)$ define the lifted set
$$
F_g=\{\;\textstyle\sum_i u_i=0,\quad \sum_i v_i=g(u_1,\ldots,u_h)\;\}.
$$
All sums here are binary. For any fixed values of all symbols $(u_j,v_j)$ outside one position $i$, exactly one symbol at $i$ satisfies both equations. Solve the primary parity first, then the secondary parity. A uniform symbol has four values; the density is one quarter. This uses the triangular form underlying semilinear quasigroups of order four. [Krotov and Potapov](https://arxiv.org/abs/math/0701519)

On the product of the four-symbol blocks, every nonconstant Walsh term of the acceptance indicator uses **all** $n$ blocks: averaging over any one block gives the constant $1/4$. A nontrivial character of the local pair $(u_i,v_i)$ has raw support on exactly two of $a_i,b_i,c_i$. Thus every nonconstant binary Walsh term has weight exactly $2n$. At least one exists by positive, nonunit density. Vanishing of all nonconstant levels through $t$ is equivalent to unchanged density on every restriction of up to $t$ coordinates by character orthogonality. Hence $m=3n$, $t=2n-1$, and equality holds in the general upper bound.

A width-three core needs at most 24 states for the lift. Process triples in its own variable order, with the spare triple last. Keep the three-state core and both running parities. Read $a_i,c_i,b_i$ consecutively, keeping one extra bit between the first two reads so the core advances on $a_i+c_i$. Accept according to the two final equations. The pairs $F_a,F_b$ have the common hyperplane $\sum_i u_i=0$, so Section 1 covers decision and search.

For each core word on which $a=b$, the spare primary bit is forced, $2^{n-1}$ secondary vectors have the required parity and the $n$ kernel bits $c_i$ are free. For a disagreement the joint count is zero. If $C$ denotes the ordinary core intersection count, the lifted count is
$$
2^{2n-1}\big(2^h-|A_{\rm core}|-|B_{\rm core}|+2C\big).
$$
The individual counts take polynomial time. One exact count at maximum immunity therefore recovers the source number of satisfying assignments. This is a polynomial-time metric reduction. With the additional scanner $F_1$ from the constant-one function, the three-way count is exactly $2^{2n-1}C$. The guard depends only on the length. The existence question for these triples is NP-complete.

## Verification and scope

Run `python3 -B check_scan_syndrome_immunity.py` in the research directory. The checks compare both emitted raw-table families with independently evaluated formulas on 28 core pairs, including all 16 pairs of unary functions, different orders, and SAT/UNSAT examples. They check exact Walsh levels, all neighbor counts for extremal fibers, count recovery, the third-scan guard and the polynomial witness finder. A further 800 pairs exhaust every pair of quarter-density languages on two and three bits, comparing the computed hyperplane, equivalence and search against enumeration. Four older cubic examples check the full-hull conclusion, including the 997-bit example. [Lift implementation](scan_syndrome_immunity.py) · [Test driver](check_scan_syndrome_immunity.py)

The [Lean file](PNPScanSyndromeImmunity.lean) proves twelve local selector, parity and cardinality identities. The algorithms, reductions and complexity bounds are proved in this note. No unconditional superpolynomial lower bound for arbitrary deterministic algorithms, nor a proof of the root declaration, follows from these results.
