# How many irreversible two-state programs does a NAND recognizer need?

14 December 2026 · @ipt01titus · [Two-state programs](PNPNandResets.lean) · [Finite NAND bounds](PNPNandResetBounds.lean) · [Grouped tables](PNPNandGrouped.lean) · [Finite synthesis](PNPNandSynthesis.lean) · [Axis scans](PNPNandAxis.lean) · [Erasure tests](PNPNandErasure.lean)

This note studies the [ordered NAND recognition step](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H3.R1.H2) of Left to Solve. The [evaluator](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean) is due to @NotoriousPyro. The result concerns a restriction on how the continuation state at a single cut can be computed. It leaves the uniform polynomial-time update problem and P versus NP open. All logarithms are binary unless marked otherwise.

## 1. A sharp threshold for a restricted model

At width $n$ a complete input is a $2^n$-bit truth table. It is legal if some code of at most $(n+1)^4$ bits computes it. A NAND gate takes two pointers of $4(n+1)$ bits each. Initial wires are false, true and the address. Missing references give false. If the code length is not a multiple of the gate length, the output is false. Otherwise the last wire is returned. There are at most $q=\lfloor(n+1)^3/8\rfloor$ gates.

Fix $2r\le n$, $M=2^r$ and $P=0^{31M}$. Consider any deterministic scanner, including every piece of information needed to continue in its state. On blocks $x\in\{0,1\}^M$, require only that the state after reading $Px$ can be computed by the following deterministic decision tree. Computing the tree description and processing answers are free.

* At most $p$ queries select from a fixed list of $m$ binary programs. Each program has an arbitrary finite sequence of addresses. Each step reads the addressed bit and applies any of the four maps of a two-element set into itself, determined by the step and the bit. A query returns the entire transformation, including both possible starting states. Orders, repetitions and lengths are unrestricted.
* At most $d$ queries return full three-state permutations. Each is a product of at most $L$ bit-dependent permutations, with arbitrary read order and repetitions. These queries need no fixed list.
* At most $t$ queries read an individual bit. All choices, including the next query type, can depend on all earlier answers. A program's own address sequence is fixed once the program is selected.

The list size counts available programs across the entire tree. The depth parameters count uses on one path. Neither is a time bound for the original machine.

**Theorem A (paper).** Put $n=2r$. Fix any integer $D\ge4$. Let $m_D(r)$ be the minimum list size among scanners correct on every input at this width, with $p,d,t,\lceil\log(L+1)\rceil\le r^D$. Allow arbitrary finite states and unrestricted nonuniform transitions. Then

$$
\boxed{\log m_D(r)=(3+o(1))\,r^3\log r.}
$$

Even replacing correctness by isolation of all easy blocks gives the same leading term. An easy block has an $r$-input code of length at most $(r+1)n^3$ bits. Isolation means its output at the cut is shared with no other block, including blocks outside that family.

**Error bound.** If $\log\max(1,m)\le(3-\eta)r^3\log r$ for fixed $0<\eta<3$ and the four path budgets are polynomial in $r$, then for every fixed $\epsilon>0$ and all sufficiently large $r$ there are at least $2^{(3-\epsilon)r^3\log r}$ erroneous complete inputs. This is sharp in the leading logarithmic term because the scanner that always rejects makes at most $2^{(3+o(1))r^3\log r}$ errors. The fraction of all complete inputs in this lower bound is very small.

The finite implications, including the calculation for prescriptions on grouped tables, are formalized below. The finite gate construction is also formalized. The asymptotic estimates, choice of parameters, multiple-collision amplification and matching upper estimate are paper arguments. Sections 9 and 10 show why the initial witness family is insufficient for general scans and how to handle additional recognition tests. Section 11 gives a stronger obstruction for every choice of the mask at once. No priority claim is made.

## 2. Why the last reset matters

A single irreversible program can distinguish the zero word from every other word by computing OR. The [previous bound for permutations](PNPNandFreeOrder.md) worked at every word. Here we select the word after seeing the list.

For a function $f$ on the cube with values in $\mathbb F_3$, use the rank of the matrix $(f(u\oplus v))_{u,v}$. A rank-$k$ certificate at $x$ is nonzero at $x$ and forces the same observation everywhere on its nonzero support. Its support has size at least $2^M/k$ by the translate argument in [the previous note](PNPNandFreeOrder.md). Multiplying certificates multiplies their rank upper bounds. A prescribed bit or a prescribed parity costs rank at most two.

**One exceptional pattern.** For any binary program and any integer $h\ge0$, a rank-$2^{h+1}$ certificate exists at every word except possibly those matching one pattern on $h$ distinct positions. The exceptional set can be empty.

Read the operations backward, through the first $h$ distinct addresses where at least one bit value gives a constant map. If fewer occur, take the whole program. Pin these addresses to their values in $x$. A constant map erases all earlier dependence. If the scan was truncated, failure to encounter such a map forces a prescribed bit at each marked address, by choosing one potential reset there. Conflicting requirements can only decrease the exceptional set. In the remaining portion every unpinned operation acts as a permutation of two states, hence as an XOR shift. Once the pins are fixed, at most one further parity determines the entire transformation. The $h$ pins and this parity give the claimed cost. This also covers a reset-free program.

Write $c_j(x)$ for the least nonnegative integer $h$ admitting such a rank bound for program $j$. If its upper tail $c_j>h$ is nonempty, the whole tail shares a pattern on $h$ positions.

**Adaptive paths.** Each permutation query costs at most $C(L)=2(1+(L+1)^2)$ in rank by the previous affine calculation. Fix the actual path through $x$. For the set $S$ of distinct binary programs on the path, impose their transformations once each. Freeze their answers and test the remaining path by rejecting the first disagreement on a bit or permutation query. This handles branches whose later binary queries would be different. If $\sum_{j\in S}(c_j(x)+1)\le B$, the number of words with the same final state is at least

$$
2^M / \left(2^B C(L)^d\, 2^t\right). \tag{1}
$$

It suffices to bound the sum for every subset of size at most $p$ at one word. No union bound over entire paths is needed. The Lean proofs are **guardTape**, **tailPattern**, **Interleaved.controlled** and **Controlled.fibre**.

## 3. Finite results with completely checked coding

**Theorem B (Lean).** For $n\ge10^6$, $2r\le n$ and $L+1\le 2^b$, correctness implies

$$
2^r\le B+(2+2b)d+t
$$

for **each** of the budgets

$$
B=3m+\min(m,p),\qquad
B=p(H+1)+\left\lfloor 2m/H\right\rfloor\quad(H=1,2,\ldots).
$$

In particular, arbitrary lengths and repeated reads in all $m$ binary programs cost at most $4m$. Choosing $H$ near $\sqrt{2m/p}$ gives an alternative of order $\sqrt{mp}+p$ when $1\le p\le m$. More precisely, if $2^B C(L)^d 2^t<2^M$, at least $2^{\lfloor n/11\rfloor^2}$ complete inputs are wrong.

Choose a random quadratic Boolean polynomial on the $r$ address bits, with independent coefficients for the constant, linear and ordered quadratic terms. Each resulting block has a code using at most $6(1+r+r^2)+1$ gates, which fits the easy budget. Duplicated monomials do no harm.

For $h>0$ prescribed positions, the chance of matching a specified pattern is at most $2/(h(h+1))$. In detail, label $i$ by $(1,i,i\otimes i)$. Single labels and pairwise sums from distinct unordered pairs are all distinct. For a pair the linear part locates a coordinate where the addresses differ. Orient the pair by that bit. The corresponding quadratic row recovers the address with bit one, and the linear part recovers the other. The constant coordinate distinguishes singles from pairs. Prescribing the bits fixes all $h+\binom h2$ associated Walsh characters of the coefficient vector. Orthogonality bounds the event's probability by the reciprocal of this number. Equivalently, square the sum of the characters with the prescribed signs and take expectations.

Consequently $\Pr(c_j>h)\le2/(h(h+1))$ for $h\ge1$. Summing tails gives $\mathbb E c_j\le3$ and $\mathbb E(c_j-H)_+\le2/H$. In the first case choose a seed whose sum of costs over the list is at most $3m$. In the second choose a seed with total excess at most $\lfloor2m/H\rfloor$, then pay $H+1$ per program actually used. The chosen seed may depend on $H$. Apply (1) to this easy word. If a different word has the same state, [the distinguishing-suffix theorem](PNPNandCollisionErrors.md) supplies the stated number of wrong answers on complete inputs.

The Lean declarations **quadraticTable**, **matchQuadratic**, **meanQuadratic**, **meanExcess**, **easyBudget**, **manyErrors** and **bitBound** check these steps. This result requires no asymptotic circuit-synthesis lemma.

## 4. A family that resists any large prescription

Suppose a distribution of easy words has probability at most $2^{-K}$ of realizing any prescribed pattern on any $h$ positions. For $m<2^K$ the one-pattern lemma and a union bound give a seed with $c_j\le h$ for every program on the list. The budget in (1) is then $p(h+1)$. This is **rarePath** and **rareErrors**. The probability of a good seed is at least $1-m2^{-K}$.

Split the address bits into $g\ge1$ disjoint groups of $k$ bits and leave any others unused. Write $T=2^k$. For each group independently choose a uniform Boolean table $u_i$ on its $T$ possible values. Output the XOR of all $g$ lookups. If $h\ge 2^{r-w}$, with $w$ a nonnegative integer, we can take any nonnegative integer $K$ satisfying

$$
K+Tw\le 1+g(T-1). \tag{2}
$$

**Proof.** Project the prescribed addresses to the $g$ groups. Inconsistent duplicates give probability zero. The projected set $U$ has at least $T^g/2^w$ points. Let $s_1$ be the number of distinct first coordinates in $U$. Keep the largest section at a first-coordinate value and repeat on the remaining coordinates. The retained section at each step has at least a $1/s_i$ fraction of the preceding points. Thus $\prod_i s_i\ge |U|$.

Each point gives an equation over $\mathbb F_2$ with a single one in each of $g$ blocks of $T$ columns. The rank of these equations is at least $1+\sum_i(s_i-1)$. Take the final retained point as a base row. For each alternative coordinate value at step $i$, subtract the base row from one row realizing that alternative within the current section. These differences are triangular by first nonzero block. Within that block they are independent. The base row is independent of the differences by the sum of its entries in the first block. This proves the rank claim, and each prescription therefore has probability at most $2^{-1-\sum_i(s_i-1)}$.

For $1\le s\le T$, $2^{T-s}s^T\le T^T$ by successive applications of $(a+1)^T\ge 2a^T$ for $1\le a<T$. Multiply over the coordinates and use the product bound to obtain $\sum_i(T-s_i)\le Tw$. This proves (2).

The Lean file [PNPNandGrouped.lean](PNPNandGrouped.lean) instead counts coefficient choices by induction, allowing one global XOR offset in each retained section. It checks **matchGreedy**, **deficit**, **projectPattern**, **groupedRarity** and **groupedErrors**. The final declaration in that file assumes every grouped table has an easy code. An arbitrary bijection splitting the address cannot guarantee this. The next construction discharges the assumption for literal groups of address bits.

## 5. Coding the grouped tables in the available gates

Here and below the asymptotics are proved on paper. The aim is to use the leading constant of the classical Shannon–Lupanov estimate. For background on counting and synthesis see [Rossman's lecture notes, section 5](https://www.math.toronto.edu/rossman/2429-L1.pdf). The following NAND-only construction gives the constant directly, using the alternating accumulator also used in [our earlier packing argument](PNPNandCollisionErrors.md).

**Single table.** For $k$ sufficiently large, take $u=\lceil3\log k\rceil$, $v=k-u$ and $s=\lfloor v-5\log k\rfloor$. Arrange the truth table in $2^u$ rows and $2^v$ columns. Divide the rows into $B=\lceil 2^u/s\rceil$ batches, numbered from one. For each batch precompute every function that is one outside the batch and arbitrary on it. Also build a common initial function $A_0$ equal to one on odd batches and zero on even ones. A multiplexer with hardwired leaves uses at most $4(2^u-1)$ NANDs per function. The total for these functions is therefore at most $(1+B2^s)4(2^u-1)$. Since $B=O(k^2)$ and $2^s\le 2^v/k^5$, this is $O(2^k/k^3)$.

For each column $c$ independently form the chain $A_j=\operatorname{NAND}(A_{j-1},F_{j,c})$ through all batches. On a row from batch $j$, every earlier step toggles the accumulator. Thus $A_{j-1}=1$ there. The current step complements the selected bit, and the subsequent $B-j$ steps each complement it once more. Use the precomputed function whose entries in batch $j$ are the desired bits XOR the parity of $B-j+1$. This realizes the column exactly, even when the final batch is short.

Select the column with another multiplexer costing at most $4(2^v-1)$ gates. [PNPNandSynthesis.lean](PNPNandSynthesis.lean) proves the finite cost formula
$$
C=(1+B2^s)4(2^u-1)+2^v B+4(2^v-1).
$$
Here $2^u\le Bs$ suffices. The row assignment is any injection into batch and within-batch indices. The declarations **program**, **chain**, **table** and **assemble** build the masks and the columns, then combine tables. In the formalization the head of a list acts last. The common initial function is chosen by induction. Two extra NANDs copy the selected output to the last wire. The total bound for $g$ groups is $G=g(C+4)+2$, allowing a four-gate XOR even for the first summand. With $8G\le n^3$ and $r+2+G<2^{4(r+1)}$, **groupedEasy** verifies the actual binary code. **synthesisErrors** combines it with the prescription and collision lemmas.

The main term $2^v B$ is $(1+O((\log k)/k))2^k/k$ since $s=k-O(\log k)$ and $2^u\ge k^3$. Thus the finite bound gives the required leading constant.

**Parameters.** Let $R=r^3\log r$. For any fixed $0<\delta<3$ choose

$$
k=\lfloor 3\log r-\log\log r\rfloor,\quad T=2^k,\quad
g=\lfloor (3-\delta)R/T\rfloor .
$$

Then $g=\Theta(\log^2 r)$ and $gk=o(r)$. There are enough disjoint address bits. Combining the $g$ tables takes at most $4g+2$ further gates including the final copy. The total gate count is at most

$$
(1+o(1))gT/k+4g+2\le (1-\delta/3+o(1))r^3 .
$$

At $n=2r$ the easy budget is exactly $r^3$ gates. The largest wire index fits in $4(r+1)$ bits for large $r$. Every seed gives an easy word.

## 6. Lower bound and errors

Suppose $p,d,t,b\le r^D$ with $b=\lceil\log(L+1)\rceil$. Take $w=\lceil(D+3)\log r\rceil$, $h=\lceil M/2^w\rceil$ and $K=1+g(T-1)-Tw$. Then $K=(3-\delta+o(1))R$ and

$$
p(h+1)+(2+2b)d+t=o(M).
$$

For $\log\max(1,m)\le(3-\eta)R$, choose $0<\delta<\eta$. The fraction of good seeds tends to one. At each good word, (1) gives at least $2^{M-o(M)}$ blocks leading to the same state. Thus an easy block is not isolated. By the distinguishing-suffix theorem no such scanner is correct.

For the stronger error claim, two coefficient arrays represent the same grouped word precisely when their differences are constants on each group with XOR zero. Indeed one can vary a single group while holding the rest fixed. Each distinct word has $2^{g-1}$ representations. There are therefore at least $(1-o(1))2^{gT-g+1}$ distinct good words. For each choose a different partner from its state class, outside the entire grouped family and outside the partners already chosen. This is possible since $gT=O(R)=o(M)$. For each disjoint pair, the separating suffixes force at least $2^{\lfloor n/11\rfloor^2}$ errors among extensions of those two prefixes. Different pairs have disjoint prefix sets. This uses the prefix-preserving construction behind [the error lemma](PNPNandCollisionErrors.md). Taking $\delta<\min(\eta,\epsilon)$ proves the stated bound.

## 7. Matching upper bound at the same cut

There are at most $2^{q\log q+O(q+n)}$ legal tables. Normalize invalid references to the false wire and discard gates not reachable from the output. For $a\ge1$ reachable gates, arbitrarily label the gates and designate the root. Counting all ordered pairs of pointers, even allowing cycles for this overcount, gives at most $a(n+2+a)^{2a}$ descriptions. Each rooted circuit has $a!$ different labelings. An automorphism fixing the root and the two ordered input slots fixes every gate reached by a path from the root. Thus the labeling action is free. Since $a!\ge(a/e)^a$, the logarithm of the quotient is at most $a\log a+O(a+n)$. Sum through $q$ and include direct wires and the false output. At $n=2r$, $q\log q=(3+o(1))R$. The same estimate applies to easy blocks with arity $r$ and gate budget $r^3$.

For any nonempty set $A$ of $J$ blocks take $\ell=2\lceil\log J\rceil+1$ fixed parity queries. Some choice has distinct fingerprints on $A$ by a union bound on pairs. A nonzero difference is killed by a uniform parity with probability $1/2$. Use a hardwired lookup to choose the unique candidate at the observed fingerprint, with a default in $A$. One further binary program checks equality with that candidate by accumulating AND of the matching bits. This decides membership on **all** blocks, and the fingerprint together with the equality answer isolates every member. All $\ell$ parity programs and the $J$ equality programs belong to one fixed list. This is the construction of **ResetBarrier.lookup**, **isolate** and **recognize**.

To implement the state of a correct scanner take $A$ to consist of **all** blocks $x$ for which $Px$ has some legal extension. Its cardinality is at most the number of legal complete inputs. One may use the trie of legal inputs with a rejecting sink, storing a node after an extendible prefix. At the specified cut the lookup and equality result return exactly that node or the sink. If $A$ is empty a constant answer suffices. Outside the cut the scanner is unrestricted. The path uses $\ell+1=O(r^3\log r)$ binary programs and zero other queries, within $r^D$ eventually. The list has size at most $J+\ell$. This proves the upper bound for correct scanners. Taking $A$ to be the easy family proves the separate isolation upper bound.

Although the logarithm of the trie size is polynomial in $n$, choosing its transitions by arbitrary lookup makes no polynomial-time guarantee. The program computing the cut state may inspect its block repeatedly. The theorem bounds the size of a description of that state in the specified observation model. It gives no lower bound on the time of an arbitrary deterministic implementation.

## 8. A complementary regime with exponentially many calls per path

The following paper variant allows a larger path budget at the expense of the constant in the exponent of the list size. Fix $0<\alpha<1$, $n=2r$ and $h=\lceil 2^{\alpha r}\rceil$. For some $c_\alpha>0$ and all sufficiently large $r$, lists of size below $2^{c_\alpha r^3\log r}$ still force errors when $p\le 2^{(1-\alpha)r-2}$ and $(2+2b)d+t=o(2^r)$.

Choose $\gamma>0$ with $\gamma<1/2$ and binary entropy $H_2(\gamma)<\alpha$. By the [Sauer–Shelah lemma](https://www.isa-afp.org/browser_info/current/AFP/Sauer_Shelah_Lemma/document.pdf), every set of $h$ addresses shatters at least $\gamma r$ coordinates, since $\sum_{i\le\gamma r}\binom ri\le 2^{rH_2(\gamma)}$. Thus every pattern on those coordinates occurs among the addresses.

Divide the $r$ coordinates into four balanced sectors. Within each sector make blocks of $z=\lfloor\log r\rfloor$ coordinates, with a possible shorter last block. Use the uniform sum over $\mathbb F_2$ of degree-four squarefree monomials satisfying the following rule. All four indices lie in one sector. Exactly two belong to a common block, and each of the other two belongs to a different remaining block.

Some sector contains $a\ge\gamma r/4$ shattered coordinates. With block counts $a_i$ and at most $r/z$ blocks there, Cauchy–Schwarz yields $\sum_i\binom{a_i}2=\Omega_\gamma(rz)$. For each pair in one block there are at least $(a-z)(a-2z)/2$ choices of the remaining two. The double block is unique. This gives $\Omega_\gamma(r^3\log r)$ distinct monomials on shattered variables alone. Their evaluations are linearly independent on the sample, by projection to the full cube on the shattered coordinates and uniqueness of the multilinear representation. Each fixed prescription therefore costs at least this many independent bits.

For the coding, precompute every subset parity within each block in at most $4r2^z$ gates in total by adding one variable at a time. Write the paired indices as $i<l$ and the remaining ones as $j<k$. For fixed $i,j,k$, combine the selected $l$ terms into one precomputed parity. Multiply it by $x_i x_j x_k$ with six NAND gates and XOR into an accumulator with four more. There are at most $r(r/4)^2/2$ such triples because after fixing $i$, at most $\lceil r/4\rceil-1\le r/4$ other sector positions remain. Thus $1+4r^2+5r^3/16\le r^3$ gates suffice for large $r$. Apply section 4 with the resulting pattern bound. Now $p(h+1)\le 2^{r-1}$ for large $r$, so (1) has room to force a collision.

## 9. A scan that isolates all the first witnesses

The grouped family is a direct sum of Boolean functions in the sense studied by [Dinur and Golubev](https://arxiv.org/abs/1904.12747). Here we require exact recovery in one pass, with the input in numerical address order. Let $x$ be a block. Write $o$ for the all-zero address. Write $a_j(i)$ for the address obtained from $i$ by clearing all coordinates outside group $j$. The unsigned address of $a_j(i)$ is at most the address of $i$. Store $x(o)$ and the $gT$ axis entries when encountered. At every address write any new entries **before** comparing the bit with

$$
x(o)\ \oplus\ \bigoplus_j \big(x(a_j(i))\oplus x(o)\big).
$$

Keep a flag recording whether every comparison has succeeded. On a grouped word, the difference in parentheses is $u_j(i_j)\oplus u_j(0)$. Summing gives precisely the required bit. Conversely, a matching final state fixes all the stored samples and the flag. If the flag is true, the samples reconstruct every bit. Hence the state of any grouped word has a singleton fibre among **all** words. This also holds with zero groups, when the predictor accepts both constant words and the empty direct sum produces just the zero word.

[PNPNandAxis.lean](PNPNandAxis.lean) proves the online invariant, address order, isolation, and exact cardinality of the declared memory type, $2^{gT+2}$. This counts representable states, not reachable ones. The external clock needs at most $r+1$ further bits. The finite theorem **outside** rules out every protocol satisfying the same list, density and path conditions as in **groupedErrors**, for this specific state map. It requires no NAND synthesis assumption.

For literal contiguous groups, a uniform implementation can enumerate all slots, compare the current address to their anchors, then retrieve the $g$ selected samples by sequential searches. The work per bit is polynomial in $r+gT$. Uniform polynomial-size examples can use $k=\lfloor 2\log r\rfloor$ and $g=\lfloor r/k\rfloor$ for $r\ge 4$. With polynomial path budgets one may take $w=O(\log r)$ large enough to make the path cheap. Then $K=\Theta(r^3/\log r)$. The work estimate is an algorithmic argument. The Lean development does not certify a TM2 implementation. This scan is a counterexample to inferring a small list from inexpensive updates alone. It does not recognize all legal NAND tables.

## 10. A smaller face allows stronger tests

To distinguish the two widths, let $R$ now denote the number of address bits at the cut, $n=2R$ and $R=r+z$. Choose any $z$ coordinates as controls. A block supported on the zero-control face has the form

$$
X(v,y)=\begin{cases}x(y)&v=0,\\0&v\ne0,\end{cases}
\qquad v\in\{0,1\}^z,\ y\in\{0,1\}^r.
$$

Here $x$ has $2^r$ bits and $X$ has $2^R$ bits. The scanner still reads the original full block at the original cut. The restriction is only a device in the proof.

**Additional observations.** Each of the $m$ listed entries may now be a two-state tape or a membership test for an arbitrary family containing at most one word supported on the face. The outcomes of a membership test can be encoded as any two fixed answers. This includes a code with minimum Hamming distance greater than $2^r$. Its two words could not differ only on the face. It also includes any family with a prescribed vector of line parities $s(y)=\bigoplus_v X(v,y)$, since on the face that vector is $x$ itself.

**Finite theorem.** The tree only has to agree with the true state on supported words with $x\ne 0$. Let $G$ be the cost in section 5 for grouped words on $r$ data bits. Suppose
$$
\begin{aligned}
n&\ge 10^6,\quad 2R\le n,\quad g\ge1,\quad gk\le r,\quad 2^u\le Bs,\\
G'&=G+3z+5,\quad 8G'\le n^3,\quad R+2+G'<2^{4(R+1)},\\
2^r&\le 2^w h,\quad K+2^k w\le 1+g(2^k-1),\quad m+1<2^K,\\
2^{(p+1)(h+1)} C(L)^d\,2^t&<2^{2^r},\qquad C(L)=2(1+(L+1)^2).
\end{aligned}
$$
Then at least $2^{\lfloor n/11\rfloor^2}$ distinct complete inputs are answered incorrectly. Here $k=u+v$ uses the row and column widths of section 5. The symbol $C(L)$ is the path charge from section 2, separate from the gate count $C$.

**Proof.** Restrict each tape and three-state product by substituting constants or individual data bits. This preserves the read count. Each new membership test becomes constant or equality to one particular payload. One binary tape implements that equality. The substitution works throughout the adaptive tree. One additional equality tape at the root supplies the correct state for the zero payload. On the remaining paths the tree is already correct for the restricted state map by hypothesis. Apply the pattern bound to the free bits. The resulting collision lifts to distinct supported blocks, since the restriction to the zero-control line recovers the payload. A disjunction of $z$ control bits costs at most $3z+1$ gates, and four gates select zero outside the face. Thus one endpoint remains easy. Apply the original distinguishing-suffix theorem at width $R$.

**What happens to the axis scan?** A function ignoring even one control bit has zero parity on every control line by pairing points that differ only in that bit. XOR preserves this property, even if different summands ignore different bits. If a scan with group size strictly below $z$ sets its flag to true, its reconstruction is a constant XOR a sum of functions each ignoring a control. On a supported word this forces $x=0$. Every nonzero supported word therefore fails *all* such scans simultaneously. This holds for every coordinate layout.

Consequently one may branch freely on any number of these unshifted validity flags. In the proxy tree each is always false. If the entire axis state is requested, its sampled bits still have to be charged as direct reads, at most $1+gT$ per request for those scan parameters. The same reasoning covers arbitrary unshifted families contained in the zero-syndrome space, including functions of algebraic degree below $z$. A nonzero prescribed syndrome can depend on the selected listed test. Arbitrary unlisted shifts are outside the bound.

[PNPNandErasure.lean](PNPNandErasure.lean) checks **compress**, **restrict**, **simple**, **patch**, **errors**, **allowedSyndrome**, **escapes** and **defeatsAxis**. The corollaries about parameters and the replacement of a whole collection of flags by false are deductions on paper. The tree in **errors** explicitly assumes the resulting agreement on the nonzero face.

For example, let $z=\lfloor R/2\rfloor$. In section 5 choose $k$ and $g$ using $R$ in place of $r$ and $R^3\log R$ for the scale. Then $gk=O(\log^3 R)$ fits in the remaining $r$ bits, and $3z+5=O(R)$ fits in the slack of the gate count. With $h=\lceil2^r/2^w\rceil$ and $w=\lceil(D+3)\log R\rceil$, the path inequality holds eventually for polynomial budgets as before. This retains the leading lower bound $(3-o(1))R^3\log R$ on the logarithm of the list size in the expanded model. The old upper construction remains available. No uniform update-time conclusion follows.

## 11. A scan that learns the mask and the polynomial

There is a stronger obstruction. Even if the controls, their number and the grouping are all hidden, **one** scan isolates all the masked witnesses above at once. It also decides an exact minimization problem for sparse Boolean polynomials.

Identify an address with the set of its one bits. Put $[R]=\{0,\ldots,R-1\}$. Write $x(i)$ for the bit at address $i\subseteq[R]$. A description is a set $U\subseteq[R]$ and a set $Q$ of squarefree monomials, identified with their supports. It means

$$
x(i)=\begin{cases}
\bigoplus_{t\in Q,\,t\subseteq i}1 & i\subseteq U,\\
0 & \text{otherwise.}
\end{cases}
$$

The erased coordinates are the complement of $U$. Even a payload with one monomial can require exponentially many monomials if the zero mask is expanded. The scanner handles the mask separately.

**Theorem.** In any address order extending strict inclusion, a one-pass scan constructs a pair $(S,P)$ describing $x$ such that $S\subseteq U$ and $P\subseteq Q$ for **every** description $(U,Q)$ of $x$. Capping the list at $B$ terms decides whether any mask permits a representation with at most $B$ monomials. Every such word is isolated from all other words by the final state. The unsigned binary order is an instance, because adding a one bit strictly increases the address.

**Algorithm.** Start with two empty sets $S,P$. Before address $i$, $S$ is the union of earlier addresses carrying a one. $P$ stores the earlier subsets $t\subseteq S$ whose Boolean Möbius coefficient $c(t)=\bigoplus_{j\subseteq t}x(j)$ is one. The coefficient formula is the standard [algebraic normal form transform](https://eprint.iacr.org/2016/673.pdf) over $\mathbb F_2$.

1. If $x(i)=1$, activate every coordinate of $i$ missing from $S$, one at a time. When activating $a$, for each current $t\in P$ insert $t\cup\{a\}$ if its address precedes $i$. Then add $a$ to $S$.
2. If $i\subseteq S$, compute the parity of the number of stored terms contained in $i$. Insert $i$ if this differs from $x(i)$.
3. In the capped version, stop growing the list as soon as it would exceed $B$. Retain a distinct overflow flag for the rest of the input.

**Why it works.** For any newly activated $a$, all previously read addresses containing $a$ had bit zero. On a previous address $t\cup\{a\}$ the coefficient formula therefore reduces to $c(t)$. This proves the copying rule, including activations of several coordinates at the same step. All proper subsets of $i$ come before $i$. Boolean Möbius inversion gives $x(i)=\bigoplus_{t\subseteq i}c(t)$, proving the insertion rule. At completion every positive address lies inside $S$, so the stored description reconstructs the entire word.

In every competing description $(U,Q)$, all positive addresses lie inside $U$. Thus $S\subseteq U$ throughout. On any subset of $S$ the mask does nothing, and the Möbius coefficient is exactly the indicator of membership in $Q$. This proves $P\subseteq Q$ at every prefix. The list only grows. Overflow cannot occur if a description with at most $B$ terms exists. If there is no overflow, the final pair itself is such a description.

**Scope of verification.** [PNPNandSparse.lean](PNPNandSparse.lean) proves **inversion**, **activate_correct**, **record_correct**, **scan_ok**, **scan_recovers**, **scan_bound**, **minimum**, **recognize** and **isolate**. The order is an explicit parameter. The Lean definition of the capped output tests all prefix sizes. The early-stop implementation and complexity bounds below are on paper and illustrated in [the independent Python checker](check_nand_sparse.py).

For numerical order use $R$ bits per monomial and a counter. The persistent memory is at most $BR+O(R+\log(B+1))$ bits. Each coordinate activation takes one pass over at most $B$ old terms. A copy is a new, distinct term because all old terms omit that coordinate. Membership of the current address in the list need never be searched for, as it has not yet been processed. Consequently $O((B+1)R^2)$ elementary bit work per input bit suffices on sequential work tapes, copying the list on each pass. These resource estimates are independent of the number of possible masks.

An information bound for isolation nearly matches that memory count. Without any masking, exactly $B$ distinct monomials already give $\binom{2^R}{B}$ distinct words by inversion. Distinct final states therefore require at least $B(R-\log B)$ bits for $1\le B\le 2^R$. For polynomial $B$ tending to infinity the leading memory term is $BR$. This is a bound for isolating the words, not a lower bound for a single membership decision bit.

**Consequence for the attack.** A Boolean function of $k$ variables has at most $2^k$ monomials. XOR of $g$ such functions has at most $g2^k$, even with overlapping groups. The previous masked family is therefore covered with $B=g2^k$, regardless of the face, the grouping or the unused bits. This gives a direct obstruction to forcing an arbitrary efficient scanner to collide at a member of that family. It does not contradict section 10, which restricts the available observations.

For an elementary example outside this representation budget, OR on $R$ variables has all nonempty monomials. Every coordinate occurs in a positive singleton, so its mask must allow all variables. It has a linear-size NAND circuit. Thus the sparse scan alone is insufficient for recognizing all small circuits. Adding a special case for OR would still leave the general problem open.


## 12. Verification and the remaining step

Use [formal-conjectures at the pinned commit](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1 and its Mathlib cache. Set RESEARCH to the absolute path of this research directory. From the configured formal-conjectures checkout run

~~~bash
lake env bash "$RESEARCH/verify_nand_resets.sh"
~~~

The script builds the eleven mathematical modules in a fresh directory and replays them with leanchecker. It also audits 71 declarations, then runs three sets of regression tests. [The reset checks](check_nand_resets.py) cover 66,301 nonempty sets, 132,096 tables across three batch configurations and 3,304 tapes. [The axis checks](check_nand_axis.py) include 197,376 inputs across six layouts and 11,640 pairs of masked inputs and layouts. [The sparse checks](check_nand_sparse.py) exhaust all 65,814 words over zero to four address bits and 67,026 mask and polynomial descriptions with all terms inside the mask. The tests do not establish the asymptotic claims.

**Remaining step.** In the ordered NAND problem, an arbitrary uniform polynomial-time update may use its entire polynomial-size memory at each step. There is no proof here that the state on even one suitable face admits the tree in **errors**. Section 11 even supplies a single scan that can isolate the entire proposed family without knowing the face in advance. The unrestricted problem and P versus NP remain open.

