# Adaptive products of three-state permutations with arbitrary read orders

14 December 2026 · @ipt01titus · [Lean proof](PNPNandFreeOrder.lean) · [Finite checks](check_free_order_three.py) · [Five-state companion note](PNPNandFivePeeling.md)

This concerns the [ordered recognition step](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H3.R1.H2) of the P versus NP project. The NAND evaluator follows [@NotoriousPyro's definition](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean). [Our previous product bound](PNPNandOrderedProducts.md) required a common order across scans. For three states we can drop that assumption, allow arbitrarily many repeated reads and give the length dependence explicitly.

The affine description of three-state permutation programs and the connection with sums of parities modulo three are classical. See D. A. Barrington, [Width-3 Permutation Branching Programs](https://people.cs.umass.edu/~barrington/publications/width3.pdf), MIT/LCS/TM-293, 1985, especially Sections 3–5. We study the fibre of a specified **full permutation**, with adaptive observations between queries. A singleton fibre distinguishes one prescribed word from all others. It need not recover the whole input. Results below are given with proofs, without a claim of priority.

## 1. Observation cost at a cut

On $M$ Boolean variables a query chooses a list of at most $L$ labels. Each label specifies an input index and two permutations of $\mathbb F_3$, selected by that bit. The reply is the entire product. Different queries may choose unrelated indices, orders and repetitions. The protocol may freely branch on all previous replies, with at most $d$ product queries and $t$ direct bit probes per execution. The list for a single query must be chosen before its evaluation. We write products in list order with rightmost permutation acting first. Reverse the list to model a forward sequence of state updates.

**Lean theorem.** Put $C(L)=2(1+(L+1)^2)$. For every input $x$, the number $N_x$ of inputs giving the same final result obeys

$$
2^M\le 2^t C(L)^d N_x.
$$

This is `FreeScan.Protocol.fibre`. The proof actually counts words following the same observations along the path at $x$. No bound on the total number of paths is needed.

**NAND consequence.** Let $n\ge10^6$, $2r\le n$, and $M=2^r$. Consider a deterministic scanner deciding whether a $2^n$-bit truth table is computed by a NAND code of at most $(n+1)^4$ bits. Suppose its **entire** continuation state after $0^{31M}x$ can be computed by this protocol as a function of the block $x$. Only this one cut is constrained. Correctness at width $n$ implies

$$
2^{2^r}\le 2^t C(L)^d,
\qquad
2^r\le t+(2+2b)d\quad\text{if }L+1\le 2^b.
$$

These are `correctBound` and `bitBound`. If the first inequality fails, the all-zero block has a distinct partner leading to the same state. This block has a short description, since a single incomplete gate returns false in the specified encoding. The [distinguishing-suffix result](PNPNandCollisionErrors.md) now gives at least $2^{\lfloor n/11\rfloor^2}$ distinct erroneous complete inputs. See `easyCollision` and `manyErrors`.

For every fixed natural $k$, at all sufficiently large even widths $n=2r$, those errors are unavoidable whenever $d,t\le r^k$ and $L+1\le 2^{r^k}$, by `eventualErrors`. This includes descriptions of the state by very long permutation programs. It provides no bound on the complexity of representing a general scanner this way.

## 2. The rank argument checked in Lean

Work over $\mathbb F_3$. For a function $f$ on the Boolean cube, `Rank f k` gives a factorization of its XOR matrix,

$$
f(x\oplus y)=\sum_{i=1}^k a_i(x)b_i(y).
$$

Ranks in this sense add under addition and multiply under pointwise multiplication as upper bounds. A bit test costs at most two. A nonvanishing function of one bit costs one because its two possible values differ by a sign.

**Support.** If $f$ is nonzero then $2^M\le k\,|\operatorname{supp} f|$. Indeed, select a basis from the row vectors $(a_i(x))_i$. Every column of the XOR matrix is nonzero somewhere, so some selected row must be nonzero in that column. Each selected row has the same support size, since XOR by a fixed word is a bijection. The union of at most $k$ row supports therefore covers the cube. This is `Rank.mass`.

**One product.** Every permutation of three points is $z\mapsto az+b$ with $a\in\{1,-1\}$. The slope of a product has rank one. If the product translation is $T$, then for **every** $c$ the function $T+c$ has rank at most $L+1$. For a first label $f_u$ and tail translation $T'$ choose $z$ outside the at most two points $f_0^{-1}(-c), f_1^{-1}(-c)$. Then

$$
f_u(T')+c=a_u(T'-z)+(f_u(z)+c).
$$

Both $a_u$ and the last parenthesis are nonvanishing functions of the queried bit. The induction costs one additional rank per label. The empty product starts at rank at most one.

Equality of a slope $a$ to a target $a_0$ has indicator $-1-a_0a$ in this field. Equality of a translation to $T_0$ has indicator $1-(T-T_0)^2$. Multiplying proves `queryRankSharp` with cost $C(L)$.

**Adaptive composition.** Freeze the actual path of $x$. Multiply the indicator for each answer along this path. Every word in its support makes the same first decision, hence faces the same next query, and so on. The product is nonzero at $x$. Its rank is at most $2^t C(L)^d$. The support bound finishes the argument. This construction avoids paying for other branches of the decision tree.

## 3. Sharp one-query results on paper

Let $I(L)$ be the largest $M$ for which some length-at-most-$L$ query has a singleton fibre on $M$ bits. Complementing labels lets us take the reference input to be zero. Then

$$
\boxed{I(2^a-1)=I(2^a)=2a-1\quad(a\ge2).}
$$

For example, sixteen reads permit testing equality with a prescribed seven-bit word. No such product on eight input bits can isolate even a single word.

### Upper bound by counting characters

Use $\chi_v(x)=(-1)^{v\cdot x}$ over $\mathbb F_3$ with the dot product taken over $\mathbb F_2$. These characters form a basis by orthogonality, since two is invertible. At a label reading bit $i$, the sign accumulated before this label is a scalar times $\chi_p$. Its contribution to the translation lies in the span of $\chi_p,\chi_{p+e_i}$. The new sign index is one of these two endpoints.

Starting at zero, the candidate set of indices for $T(x)-T(0)$ therefore has size at most $L+1$. It contains zero and the final sign index $s$. For $s\ne0$ restrict to the sign-equality space $s^\perp$ of dimension $M-1$. The two endpoints coincide as characters on this space, leaving at most $L$ candidate characters. For $s=0$ stay on the entire cube.

Let $f$ be the restricted translation difference, $m$ the dimension of its domain and $k$ its actual number of nonzero Fourier coefficients. Isolation requires $f^2=1-\delta_0$. Every nonconstant character has nonzero coefficient on the right. On the left, only sums of two distinct support indices contribute off the origin. Thus

$$
2^m\le1+\binom{k}{2}.
$$

If $s\ne0$ then $2^M\le 2+L(L-1)$, and otherwise $2^M\le1+L(L+1)/2$. For $L\ge3$ both are strictly below $L^2$, proving the desired upper bounds at powers of two and their predecessors.

The argument also gives a path-dependent refinement of Section 1. Fix the probed bits, then all signs together, leaving an affine space of codimension at most $t+\rho$ where $\rho$ is the rank of the restricted sign equations. Index the product queries on the path by $j$. Put $k_j=L_j$ if its sign varies after fixing the raw bits, and $k_j=L_j+1$ otherwise. On the common sign space each translation equality indicator has at most $1+\binom{k_j}{2}$ characters. The expansion of their product and the support argument from Section 2 give

$$
2^M\le N_x\,2^{t+\rho}\prod_j\left(1+\binom{k_j}{2}\right).
$$

### Construction by joining two Gray paths

For any $r,s\ge1$, a query of length $2^r+2^s-1$ isolates $r+s+1$ bits. Use two disjoint data blocks of sizes $r,s$ and one fresh bit. Let $A,B$ be the corresponding subspaces of frequency vectors on the data bits. The function

$$
D(x)=2-2^{-r}\sum_{u\in A}\chi_u(x)-2^{-s}\sum_{v\in B}\chi_v(x)
$$

counts the nonzero data blocks in $\mathbb F_3$, so its only data zero is the all-zero word.

Traverse a reflected Gray path in $A$ ending at zero and a Gray path in $B$ starting at zero. Share zero once. At a vertex $p$ with outgoing edge in direction $i$ use $z\mapsto(-1)^{x_i}z+c_p$, where $c_p$ is the coefficient of $\chi_p$ in $D$. At the last vertex use the fresh bit for the sign. If the first vertex is $w$, the sign before $p$ is $\chi_{w+p}$. Hence the product translation is $\chi_w D$. A zero translation forces both data blocks to vanish. The final sign then fixes the fresh bit. Setting $r=s=a-1$ gives the displayed equalities. Identity labels allow padding.

Disjoint copies can isolate $d(2a-1)+t$ bits with $d$ queries of length $2^a$ and $t$ probes. Thus the leading factor of two on $d\log_2 L$ is necessary, even for nonadaptive queries.

### Exact small lengths

| Allowed length $L$ | 0 | 1 | 2 | 3–4 | 5–6 | 7–10 | 11–14 | 15–19 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $I(L)$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |

For $L=1,2$ read each bit once using distinct nonidentity involutions on bit one and identity on bit zero. The upper bound follows from the number of bits read. For subsequent ranges the constructions use $(r,s)=(1,1),(1,2),(2,2),(2,3),(3,3)$ respectively. To prove the upper endpoints it suffices to rule out isolation on one extra bit, since other bits could be fixed at the target.

* For $L=4$ the power-of-two bound applies. At $L=6,M=5$ the sign must vary. On the four-dimensional sign space, the six candidate indices would have to realize all 15 nonzero pair sums without repetition. They form a connected graph using the projected coordinate edges, since each step adds at most one adjacent vertex. Every projected direction labels at most one undirected edge by uniqueness of pair sums. Thus the graph has at most five edges. Connectivity forces a tree and five distinct nonzero coordinate directions. The prefix-sign walk is closed modulo the final sign, so traverses every edge evenly. Each original bit must have toggled the sign an even number of times. This contradicts the nonzero final sign index.
* For the remaining upper endpoints $L=10,14,19$ with $M=6,7,8$, respectively, the constant-sign bound rules out $s=0$. Compare the constant coefficients in $f^2=1-\delta_0$. Since each nonzero coefficient of $f$ is $\pm1$, one gets $k\equiv1-(-1)^m\pmod3$. For $m=5$, pair counting requires $k\ge9$, so the congruence gives $k\ge11$.
* For $m=6$, counting and congruence require $k\ge12$ and $3\mid k$. If $k=12$, the 66 pairs cover 63 nonzero directions with only three excess pairs. A repeated sum gives four distinct vertices with sum zero. Their three pairings already account for all excess, giving three doubled directions. For each of these directions the two coefficient products must sum to $+1$ in $\mathbb F_3$, since twice that sum is $-2^{-6}$. Both products must be $-1$. All six edges of a four-vertex set cannot have endpoints of opposite sign. Hence $k\ge15$.
* For $m=7$, counting requires $k\ge17$ and the congruence gives $k\equiv2\pmod3$. If $k=17$, the 136 pairs cover 127 directions, so at least 118 directions occur only once. Each singleton pair needs opposite coefficient signs because twice its product is $-2^{-7}$. At most $8\cdot9=72$ pairs can have opposite signs. Thus $k\ge20$.

**A few exact multi-query cases.** On the sign space center coordinates at the reference input. The coefficients of each translation difference sum to zero. Partition the nonzero coefficients into opposite pairs and then triples of the same sign. Equating the characters within each part imposes at most $\lfloor 2k/3\rfloor$ homogeneous binary equations and makes that translation difference vanish. This gives a subspace inside the path fibre. Including the sign equation, a length-three or length-four query costs at most three equations, and a length-five query at most four. The same statements hold for any mixture on an adaptive path. The disjoint constructions meet these singleton bounds.

## 4. Verification and limits

[The Python check](check_free_order_three.py) evaluates the construction for $1\le r,s\le6$ on 31,752 words and 95,256 point images. It separately rules out singleton fibres for $(L,M)=(4,4),(5,5),(6,5)$ by exhaustive enumeration of 708,912 normalized lists in total. Normalization factors out the reference product by conjugating each alternative by the original suffix. Repeated occurrences of an input bit remain tied to that bit. Relabelling inputs in first-use order loses no case.

To reproduce the formal portion, use the configured Lean 4.33.1 environment of [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Export `RESEARCH` as the absolute path to a writable copy of this directory. From the formal-conjectures checkout run

```bash
lake env bash -ec '
  cd "$RESEARCH"
  export LEAN_PATH=".:$LEAN_PATH"
  for f in PNPNandCollisionErrors PNPNandOrderedProducts PNPNandFreeOrder
  do
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$f.olean" "$f.lean"
    leanchecker -v "$f"
  done
  python3 -B check_free_order_three.py
'
```

The kernel replay passed. Fifteen audited declarations in `FreeScan` use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The sharper results of Section 3 are arguments on paper. Neither the computations nor the theorem imply an unrestricted time lower bound. A single irreversible OR scan can isolate the zero word, so extending an every-word fibre estimate to that case would be false.
