# How many complete NAND tables does one collision spoil?

13 December 2026 · [Lean proof](PNPNandCollisionErrors.lean) · [Earlier isolation argument](PNPNandIsolation.md) · [Adaptive queries](PNPNandAdaptiveDegree.md)

This note studies [the ordered recognition step](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H3.R1.H2) of the P versus NP project. The encoded evaluator follows [the definition contributed by @NotoriousPyro](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean). The finite results in Sections 1–3 are proved in the accompanying standalone Mathlib file. Section 4 is a further argument on paper. The existence of a suitable collision for every efficient scanner remains open.

## 1. A conditional bound on wrong decisions

A complete table has $2^n$ bits, addressed in increasing binary order. A table is legal if its function is computed by a code of at most $(n+1)^4$ bits. Each gate is NAND with two $4(n+1)$-bit pointers. Initial wires are false, true and the input in order. An invalid reference reads false. An incomplete final gate makes the program return false. An empty program returns the last initial wire.

Let $n\ge 10^6$, $2r\le n$, $M=2^r$ and $P=0^{31M}$. An $M$-bit word $x$ is **easy** if it has an $r$-input code of length at most $(r+1)n^3$ bits. Fix any other $M$-bit word $y\ne x$. Let $T^+(x,y)$ consist of suffixes $v$ for which $Pxv$ is a legal complete table and $Pyv$ is an illegal complete table. Put $b=(n+1)^4$ and $\ell=\lfloor n/10\rfloor$.

**Distinguishing suffixes.** The following directional bound holds for every such pair, independently of any scanner.

$$
(2b+1)|T^+(x,y)|\ \ge\ 2^{\ell^2}.
$$

**Errors on full inputs.** Fix any deterministic left-to-right scanner at this width. Include the entire information needed to continue in its state. If the states after $Px$ and $Py$ coincide, the scanner gives wrong answers on at least

$$
\boxed{2^{\lfloor n/11\rfloor^2}}
$$

distinct complete tables. The assertion holds even if the scanner has unlimited memory and arbitrary update functions. In that case the collision can of course be avoided. The conclusion follows from the collision assumption alone, with no premise that the scanner is correct on other inputs.

For each separating suffix, the scanner gives the same answer to the two extensions. Choose the misclassified extension. The suffix is recovered by dropping the first $32M$ bits, so choices for distinct suffixes are distinct. Finally $2b+1\le 2^{4n+2}$ and $\ell^2-\lfloor n/11\rfloor^2\ge 4n+2$ throughout the stated range.

This count is superpolynomial in the table length $N=2^n$. It is a count of **mistakes**, not a running-time estimate. As a fraction of all $2^N$ input tables the guaranteed proportion can be extremely small. The bound also implies that a scanner with at most $N^c$ total mistakes for fixed $c$ must isolate every easy endpoint at all sufficiently large widths.

## 2. Why the suffixes are distinct

Start with the five selector groups in the [independent-edit construction](PNPNandIsolation.md). The high $h=n-r$ address bits have room for $2b+1$ choices of one bit per group. For the unedited function, AND the data circuit for $x$ with the conjunction of the five group ORs. Each selected support of size five identifies a block where $x$ is present, and we may replace that block by $y$. For an edit, permute the chosen five bits to the last five high positions. Its first 31 blocks are zero, block 32 is $x$ before the edit and $y$ afterwards, and the rest of the table agrees on both sides.

**Keeping a matrix outside the edits.** Choose six distinct high bits and also two disjoint lists of $\ell$ further high bits, denoted $R_i$ and $C_j$. These positions can overlap the selector groups. For each binary matrix $B$ of order $\ell$, when all six guard bits are set, switch the output to

$$
G_B(R,C)=\bigwedge_{i=1}^{\ell}\left(R_i\ \vee\!
 \bigvee_{j\,:\,B_{ij}=1}C_j\right).
$$

On every address used in the first 32 blocks of an edit at most five high bits are set. The guard is therefore false, even if some selected variables double as guard inputs. On a guarded address set every row bit except $R_i$ to one, set $R_i$ to zero and set only $C_j$ to one among the column bits. This reads $B_{ij}$ for every edited version of the table, independently of $x$ and $y$.

The original short circuit uses at most $\lfloor n^3/8\rfloor$ gates. The guard, the matrix, the five groups and a multiplexer fit into the remaining budget. The Lean proof bounds eight times the new gate count by

$$
n^3+80n+80\ell^2+160\ell+1456\ \le\ (n+1)^3.
$$

It verifies the fixed-width pointers and the handling of degenerate codes. The large cutoff simplifies the estimates.

**Choosing a boundary edge.** At fixed $B$ the empty edit set is legal. The $2^{2b+1}$ vertices are distinct, since an address where $x$ and $y$ differ detects a changed block. There are fewer codes than vertices. Along a path from the empty edit set to an illegal vertex take the first legal-to-illegal edge.

Before selecting the matrix, fix one permutation per edit index. For each matrix the chosen edge now yields an index $i$ and a suffix $v\in T^+(x,y)$. Knowing $i$ and $v$, reconstruct $Pxv$, undo the fixed permutation and read every matrix entry on guarded addresses. Thus $B\mapsto(i,v)$ is injective even though the path, the edge and all preceding edits may depend on $B$. Charging at most $2b+1$ indices per suffix proves the bound.

## 3. Query cost, state errors and final answers

The Lean file also formalizes the finite part of the [adaptive query argument](PNPNandAdaptiveDegree.md). On a Boolean cube of dimension $m$ let the available features be decision trees of depth at most $t$. A deterministic protocol asks polynomials in the features over a single prime field $\mathbb F_p$. Each new query and the final output may depend arbitrarily on earlier answers. There is no other input access. At a point $z$ let $B(z)$ be the sum of the degrees on its path and $D=(p-1)tB(z)$.

On **every** face through $z$ with $j$ free coordinates there are at least $2^{\max(0,j-D)}$ points with the same protocol output, including $z$. To prove it, freeze the queries on the path through $z$ and substitute the feature polynomials. On any subface with more than $D$ free bits, the Chevalley–Warning argument supplies a distinct partner of any solution. Pick a coordinate separating a pair of solutions. Both halves are nonempty and inherit the property on their remaining coordinates. Induction yields the count.

There are two different error statements.

* If the true scanner is correct on all tables, its state at the easy word is unique. An approximate state predictor correct there must therefore predict the wrong state at least $2^{\max(0,j-D)}-1$ times on that face. This assumes an injective embedding of the cube into the blocks and only one easy base point.
* If the protocol computes the true state exactly on the embedded cube and $D<m$ at an easy point, a distinct partner gives a state collision. Section 1 then forces at least $2^{\lfloor n/11\rfloor^2}$ **wrong final decisions**. This time the scanner itself may be inaccurate.

For parity queries on the original bits take $p=2,t=1$. Even if a polynomial number of complete-table errors is allowed, an exact protocol for computing the state on the entire block needs at least $M$ parity queries on each easy input for all sufficiently large $n$. An unrestricted scanner can simply read all $M$ bits. The query result by itself gives no superlinear runtime bound.

## 4. A stronger asymptotic estimate on paper

The same argument permits an arbitrary short circuit in place of the matrix. This yields a sharper count and identifies the leading term when the starting circuit is very small. This section is separate from the machine-checked finite bound.

Let $q=\lfloor(n+1)^3/8\rfloor$. Suppose $x$ uses $a\le\lfloor n^3/8\rfloor$ gates, allowing a constant number of gates to normalize empty or malformed codes. Reserve $Cn$ gates for the selector groups, normalization, guard and output selection, for a sufficiently large absolute integer $C$. Write $s=q-a-Cn$. Then $s=\Omega(n^2)$ even at the largest allowed $a$. We have

$$
\log_2 |T^+(x,y)|\ \ge\ s\log_2 s-O(s\log_2\log_2 s).
$$

In particular the bound is $\Omega(n^2\log n)$ on the logarithm, uniformly over easy endpoints. When $a=o(q)$ the logarithm is $(1-o(1))q\log_2 q$, as the matching upper estimate below shows.

Here is the packing argument, adapted from [the earlier NAND family](PNPNandMemory.md), with only one component. Set $L=\log_2 s$, $K=2^{\lfloor\log_2 L\rfloor}$, $w=\lfloor L-6\log_2 L\rfloor$ and $B=\lfloor s/(K+8)\rfloor$. Use high variables disjoint from the six guard bits to address one of $B$ groups, one of $K$ rows and one of $w$ columns. This takes $O(\log s)$ variables. Extra binary addresses are irrelevant. Each group holds $K$ independent words of $w$ bits.

Build indicators for row and column addresses and a shared bank of the $2^w$ column functions, one per word, setting unused columns to false. It suffices to OR the relevant column indicators separately for each function. For each row $i$ and word $u$ also build the NAND of the row indicator and the column function of $u$. The shared cost is $O((K+w)2^w+\operatorname{poly}(L))=o(B)$.

In each group start an accumulator at the negation of the low row bit. In zero-based row order, use one NAND of the accumulator and the corresponding bank output per row. On an input selecting row $i$, the first $i$ gates toggle the accumulator to true. The active gate gives the chosen word bit. The last $K-1-i$ gates toggle it, so store a complemented word when that number is odd. This uses exactly $BK$ gates. A binary multiplexer, padding unused leaves to the next power of two, costs at most $7B$ more gates for large $B$ using shared negated selectors. Thus the whole tag fits in $s$ gates. All pointers have the required width. Every one of the $BKw=s\log_2 s-O(s\log_2\log_2 s)$ bits can be read under the guard, so distinct tags give distinct functions there. The same index-and-suffix injection loses at most $\log_2(2b+1)=O(\log n)$ bits.

For the upper estimate, each positive extension is a different legal table. Discard gates unreachable from an output. With $u\ge 1$ reachable gates, visit the two ordered input pins of each gate depth first, numbering gates on first encounter. Exactly $u-1$ of the $2u$ pins discover a new gate. Record a flag on each pin and one reference to a numbered gate or initial wire for each of the $u+1$ remaining pins. This determines the rooted circuit. Invalid pointers can be replaced by the false wire. Including the initial-wire cases, the number of tables is at most $\sum_{u=0}^q4^u(n+2+u)^{u+1}$. Its logarithm is at most $q\log_2 q+O(q)$.

For a prescribed merger of exactly these two prefixes, a scanner with unrestricted resources can retain the complete word up to the cut, identify the two designated prefixes there, and retain the whole suffix afterwards. It makes one mistake per suffix on which the legalities differ and none on the other inputs, by treating the merged class as the first prefix. No scanner imposing that merger can do better. The number of distinguishing suffixes in either direction is at most twice the total number of legal tables. Consequently for $a=o(q)$ the minimum error count under this prescribed merger has logarithm $(1-o(1))q\log_2 q$ as well.

## 5. Verification and limits

[PNPNandCollisionErrors.lean](PNPNandCollisionErrors.lean) is a standalone research file with a single Mathlib import. Use Lean 4.33.1 and the Mathlib revision of [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run the following in a prepared project containing the file.

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o PNPNandCollisionErrors.olean PNPNandCollisionErrors.lean
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH" && leanchecker -v PNPNandCollisionErrors'
```

Compilation and kernel replay succeeded. The audit of the eight main theorems found only `propext`, `Classical.choice` and `Quot.sound`. The key results are `NandCube.manySuffixes`, `NandCube.collisionErrors`, `NandFiber.multiplicityOn`, `NandFiber.errorBoundOn` and `NandFiber.cheapPathErrors`. This file has no dependency on the pending reduction. It is not a submission to the official queue.

The outstanding computational task remains to produce one collision with an easy endpoint for every uniform, polynomial-state, polynomial-update scanner. Even very many wrong answers **conditional on a collision** give no guarantee of finding that collision. The restriction argument for shallow Boolean features in the earlier note and the packing refinement in Section 4 have not been formalized. No conclusion about P versus NP is claimed.

