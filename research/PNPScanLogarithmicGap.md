# The logarithmic immunity gap for two width-three scanners

**Theorem.** Let two explicit deterministic width-at-most-three scanners read each of the same $m$ Boolean coordinates once, in arbitrary individual orders. Each accepts exactly a quarter of the cube, and its acceptance density remains a quarter when any at most $t$ coordinates are fixed to any values. Set $d=m-2t-1$. A deterministic algorithm counts their common words exactly and produces one when they have a common word, in $2^{O(d)}\operatorname{poly}(m)$ bit operations. In particular for every fixed $C$, the class $d\le C\log_2 m$ is solvable in polynomial time. The order $t$ can be computed from the two transition tables. One may use a separate order for each scanner and take the larger resulting gap in the bound.

The [previous report, desk note 1771892](PNPScanFixedGap.md), obtained $2^{O(d^3)}\operatorname{poly}(m)$ and left $d=\Theta(\log m)$ open. The change is to represent the acceptance indicator as a signed sum of products of one-bit functions. The terms can cancel. A width-three layer needs only one observable state and one further state indicator in a scalar recurrence. This avoids enumerating the leaves of a decision tree for a low-degree Boolean function.

## 1. A sparse prefix statistic

Write the scan in native read order as a prefix $x$ of length $n=m-t$ and a suffix $y$ of length $t$. A reached state at the cut has weight equal to its number of reaching prefixes. Every suffix selects accepting states of weight $2^n/4$, by pinning all its bits. If it selects a pair, the third state carries three quarters of the weight and that pair is the only possible pattern. If two distinct patterns occur they must therefore be singletons, and a third singleton cannot occur since the weights sum to $2^n$. These statements concern reached states, each of positive weight.

With one pattern, acceptance $f(x,y)=F(x)$ depends only on the prefix. With two patterns, there are two live states and one dead state. The suffix acceptance functions of the two live states are complements. After either next bit they again form a complementary pair; among at most three Boolean residual functions there can be only one unordered complementary pair. Induction shows that the first live state's acceptance is an affine parity of suffix bits. The other is its complement. Both occur, so the parity is balanced. Let $L(x)$ indicate that the prefix reaches either live state.

Use Walsh characters $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$ and normalized Fourier coefficients (expectations under the uniform distribution). The function $G(x)=4\mathbb E_y f(x,y)-1$ has zero coefficients at all levels $0,\ldots,t$. The mean vanishes by quarter density. For nonempty $S$ of size at most $t$, condition on the bits in $S$ and use the unchanged density. Hence $H=\chi_{[n]}G$ has degree at most $d=n-t-1$, since multiplication by full parity complements the Fourier index.

An integer-valued Boolean-cube function of real degree at most $d$ has Fourier coefficients in $2^{-d}\mathbb Z$. Indeed its multilinear polynomial in the zero-one coordinates has integer coefficients by finite differences. Substitute $x_i=(1-\chi_{\{i\}})/2$ in every monomial. Parseval now bounds its Fourier support by $4^d$ times its mean square. Multiplication by a character preserves support size. The Boolean special case is standard. [Fourier granularity and sparsity, Fact 2.6](https://eccc.weizmann.ac.il/report/2014/174/revision/2/download/)

In the one-pattern case $G=4F-1$ takes values $-1,3$ with mean square three. Thus $F$ has at most $1+3\cdot4^d$ nonzero coefficients and its Fourier expansion already has the required product form. In the two-pattern case $G=2L-1$ is sign-valued, so $L$ has support at most $K=1+4^d$. The particular live state reached can still affect acceptance. The following steps recover that missing information.

## 2. Isolating a state at every prefix layer

At depth $j\le n$ consider the function $L(x_1,\ldots,x_j,0,\ldots,0)$. Compute the states that yield value one on that all-zero continuation by running its transitions backwards. If the probe takes both values on the reached states, one of its two sides contains exactly one reached state $s_j$, because there are at most three. The indicator $A_j=[q_j=s_j]$ of this state is either the probed function or its complement. Substituting zero in the known Fourier expansion of $L$ simply drops the suffix indices from each character. Including a possible constant, $A_j$ has at most $K+1$ Fourier terms.

If the probe is constant on reached states, restricting $H$ to that same continuation gives plus or minus the parity of **all** $j$ input bits. Its real degree is exactly $j$, and restriction does not increase degree. Hence $j\le d$. Choose any state $s_j$. Its indicator $A_j$ has at most $2^j\le2^d$ Fourier terms by the size of its whole domain. This also handles the initial layer and unused state names. In both cases $A_j$ is computable with $O(4^d)$ product terms.

## 3. Recovering the hidden state with one scalar recurrence

At layer $j$ name the other two states $p_j,r_j$ and write $B_j=[q_j=p_j]$. The indicator of $r_j$ is $1-A_j-B_j$. Fix the desired carried state $p_{j+1}$ in the next layer. For its physical input bit $b$, let $v_u(b)$ be one or zero according as state $u$ transitions to $p_{j+1}$ or elsewhere. Summing over the three possible current states gives the pointwise identity
$$
 B_{j+1}=v_{r_j}+(v_{s_j}-v_{r_j})A_j+(v_{p_j}-v_{r_j})B_j .
$$
All three multipliers are one-bit functions, with values in $\{-1,0,1\}$. In a sum of products of one-bit factors, multiplying by a single such factor preserves the number of terms. Each layer adds at most $1+|\operatorname{supp}\widehat A_j|$ terms. Since $B_0$ is constant, any desired final prefix state indicator has a representation with $O((n+1)4^d)$ terms. The recurrence is exact even if the physical identities assigned to $s_j,p_j,r_j$ change completely from one layer to the next.

Choose $p_n$ to be the first live state and write $S(y)=2 f_{p_n}(y)-1$, a signed suffix character. If the prefix is dead the output is zero. If it reaches one of the two live states the suffix accepts with opposite orientations. In all three cases,
$$
 f(x,y)=\tfrac12 L(x)(1-S(y))+S(y)B_n(x).
$$
Therefore the whole scan has $O((m+1)4^d)$ product terms in physical coordinates. This proof controls the size of a **signed** representation; an individual term is not required to describe an accepting set.

## 4. Listing and contracting the terms uniformly

The small Fourier expansions can be recovered from the explicit transitions without searching all subsets of size at most $d$. For a prefix program with Boolean terminal column $u$, write $T_{i,0},T_{i,1}$ for its row-stochastic deterministic transition matrices. A Walsh coefficient is the initial state row times the ordered product of $T_{i,0}+T_{i,1}$ for absent coordinates and $T_{i,0}-T_{i,1}$ for present ones, contracted with $u$, divided by $2^{\text{prefix length}}$.

Traverse coefficient choices from the root. For a partial choice let $v$ be its resulting row vector. Precompute backwards the possible terminal columns of all *ordinary* remaining input words. These are subsets of at most three states, so at most eight different columns occur per layer. A partial choice has a nonzero coefficient below it exactly when $v$ has nonzero inner product with at least one of these columns. This follows because the remaining Walsh transform is invertible. For $k$ nonzero coefficients at length $j$ the traversal visits $O((j+1)(k+1))$ nodes including discarded children. All vectors used along a path have $O(m)$-bit entries. The blind-layer indicator may also be obtained by a full transform on its at most $d$ bits. Quarter density and maximum immunity are recognized in polynomial time by the [two-copy spectral calculation](scan_fixed_immunity_gap.py) from the previous report.

In the implementation a term is a dyadic weight times a character on a subcube. Each unary multiplier in the recurrence either vanishes, fixes one bit with a sign, or is a signed constant or character. This representation is closed under multiplication. Two terms from different scans are multiplied using their physical coordinates. Conflicting pins give zero. The sum of their product is also zero when a variable in the resulting character is free. Otherwise it is the signed weight times $2^{m-\#\mathrm{pins}}$. Equivalently, a sum over assignments of a product of unary factors is a product of the corresponding one-bit sums.

Summing all pairs gives the intersection size, with at most $O((m+1)^2 16^d)$ candidate pairs. To find a witness, successively pin the next bit to zero when the resulting count is positive and to one otherwise. Use the two compiled representations for all these counts; immunity need not survive the pins. Mask operations, exact arithmetic and aggregation per term cost polynomial time in $m$ (sorted keys suffice). Dyadic denominators and the accumulated numerators have $O(m+\log(m+1))$ bits, including intermediate cancellations. This proves the uniform time bound and its polynomial consequence for logarithmic $d$.

## 5. What the bound implies

A universal superpolynomial lower bound on the logarithmic-gap promise would contradict this explicit deterministic algorithm. The preceding note shows that a uniform $2^{o(d)}\operatorname{poly}(m)$ algorithm for **all** gaps would contradict the deterministic Exponential Time Hypothesis, via sparse 3-SAT. Thus the singly exponential dependence has the correct exponent order under ETH. Its larger-gap obstruction at $d=O(\log m\,\log\log m)$ is conditional as well. This result settles the specified promise case; the unrestricted separation of P and NP remains open.

## Verification

[Executable solver](scan_logarithmic_gap.py) · [Reproduction checks](check_scan_logarithmic_gap.py) · [Checked Lean lemmas](PNPScanLogarithmicGap.lean)

Run **python3 -B check_scan_logarithmic_gap.py** in the research directory. All representable quarter-density truth tables in one fixed order through four bits, across all admissible immunity orders, give 852 cases. The tests compared 13,328 word indicators and 852 mixed-order intersection counts and checked the returned witnesses. Another 12,240 word evaluations check hidden-state transport on unrestricted random width-three tables. Independent full Walsh transforms verified all coefficients in 192 spectra. Further comparisons cover 240 pinned intersections and 16 pairs checked against the previous solver.

For a family with $h$ core bits and two parity pads of length $2^h$, both scanners have exact order $2^h-1$. Pinning the entire mandatory-even pad to an odd word witnesses failure at the next order. Thus $m=h+2^{h+1}$ and $d=h+1=\Theta(\log m)$ along this family. Six instances with $h=3,\ldots,8$ were checked against independent enumeration of the small core followed by the exact two-pad count. At $m=520$, both measured orders are 255, $d=9$, and the count is exactly $21\cdot2^{510}$. Two additional 134-bit pairs exercise an empty intersection and a forced nonzero witness.

The Lean module proves the finite split, the scalar update, dyadic denominator and support bounds under their stated hypotheses, orthogonality for full parity and its blind-prefix degree consequence, the additive size bound for iterated updates, and exact contraction of product terms. In the project's Lean 4.33.1 Lake environment compile the module and run **leanchecker -v PNPScanLogarithmicGap** with the output directory on LEAN_PATH. The assembly of these lemmas into the full scanner theorem and its bit-complexity analysis is the mathematical proof above.
