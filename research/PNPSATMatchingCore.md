# Exact-one SAT after degree-two matching and parity projection

Research follow-up to Left to Solve note #1355508. The target `ComplexityTheory.P_ne_NP` remains open. This work concerns signed exact-one constraints, in which exactly one literal **position** in each row must be true. Repetitions and arbitrary signs are allowed.

## A decision algorithm with a projected rank bound

Let H be the set of variables with at least three occurrences, b its size, and N the input length. Write every row as an equation over GF(2) by replacing “exactly one” with “odd.” A negative literal contributes its variable plus 1. Construct the following projection onto the bits in H.

1. Make a vertex per row. Each variable appearing twice joins its two rows; a loop is allowed. Mark a component as open if it contains a variable appearing once.
2. In each component without a singleton, sum its row equations modulo two. Keep the coefficients of H and the right-hand side, including signs. For an open component retain no equation.
3. Row-reduce the retained equations. If they conflict, return UNSAT. Otherwise let r be their coefficient rank and enumerate the affine space of size exactly **2^(b−r)**. For each high-variable vector, solve the remaining exact-one constraints by general graph matching.

**Why the projection is exact for parity.** The column of a twice-occurring variable with distinct endpoint rows has a 1 at each end. A loop gives the zero column. In a connected component, the edge columns span all even-weight row vectors: choose a root and a spanning tree and add the edge to a leaf whenever its current parity is odd; discard that leaf and continue. The remaining root bit equals the original total parity. A singleton supplies a unit column, so an open component spans the whole row-vector space. The signs affect only the right-hand side. Different components have disjoint low variables. Hence the retained equations are necessary and sufficient for **some parity completion** of the high-variable vector. This gives a deterministic decision and witness algorithm in time 2^(b−r) poly(N) for a consistent relaxation. This count measures outer candidates; early success or stronger deductions can avoid enumeration.

**Exact matching completion.** Fix the high bits. A row already containing two true positions rejects this branch. A row with one such position must receive zero more; omit its clause vertex and all external edges to it. Otherwise create its clause vertex. Make two copies of the following graph. Each remaining occurrence has its own port with an edge to its active clause. Two occurrences of equal sign are joined directly: either both ports go to clauses or neither does. For opposite signs, use a fresh center adjacent to the two ports: exactly one port goes to a clause. Join each singleton port to its twin across copies. A solution gives a perfect matching by mirroring the solution in both copies and joining unused singleton ports. Conversely a perfect matching restricted to either copy gives a consistent setting of each variable and covers each active row once. A covered occurrence reads false. For reconstruction, compare the selected external edge at the first port with the first literal's sign. Even repeated literals in the same row use separate ports. The graph has linear size and maximum degree three for clauses of width at most three. The two-copy graph tests existence; counting all of its perfect matchings can overcount solutions.

The polynomial degree-two result and branching on higher-occurrence variables are known. The classical two-copy treatment and early references can be found in the discussion of Exact Satisfiability, chapter 3 of [BRICS DS-04-5](https://www.brics.dk/DS/04/5/BRICS-DS-04-5.pdf). The matching algorithm uses Edmonds' [Paths, Trees, and Flowers](https://doi.org/10.4153/CJM-1965-045-4). The rank bound above uses elementary elimination. No claim of priority is made.

## A connected family that the full parity system cannot distinguish

For any k ≥ 3 use 3k variables, named a_i, b_i, c_i with i modulo k, and 3k distinct triples

    (a_i, b_i, c_(i+j))       for j = 0, 1, 2.

Every variable occurs exactly three times, and the incidence graph is connected. Define F+ using only positive literals. To form F− change the signs on just three rows:

| Row (i,j) | Changed row in F− |
|---|---|
| (0,0) | (¬a_0, b_0, ¬c_0) |
| (0,1) | (a_0, ¬b_0, ¬c_1) |
| (1,0) | (¬a_1, ¬b_1, c_1) |

Exactly two sign flips per changed row preserve the entire parity system, including its constants. Subtract the j=0 and j=1 equations at each i: every c_i has a common value q. Then b_i = 1 ⊕ q ⊕ a_i. Conversely any q and any k a-bits satisfy **all** the parity equations with these b-bits and uniform c-bits. The full affine solution space thus has dimension k+1 and size 2^(k+1); r = 2k−1.

* For F+, q=0 permits either of the two opposite choices for each pair a_i,b_i. For q=1 they must all be zero. There are exactly 2^k+1 solutions.
* For F−, q=0 forces (a_0,b_0)=(1,0) in row (0,0), and (0,1) in row (0,1). For q=1, row (1,0) forces a_1=b_1=1, while unchanged row (1,1) forces a_1=b_1=0. Both branches contradict.
* Thus a parity-only filter leaves exponentially many candidates even for one connected component and even for an unsatisfiable input. The displayed argument itself decides both families in linear time by branching only on q and then checking each independent pair. It gives no lower bound for other SAT algorithms. Moore and Robson established NP-completeness for the wider class of planar cubic monotone 1-in-3 SAT in [Hard Tiling Problems with Simple Tiles](https://arxiv.org/abs/math/0003039).

At k=20 the two 60-variable formulas have identical 2,097,152 parity candidates. Their actual solution counts are 1,048,577 and zero.

## An automatic two-branch test, and its limit

Compute the complete affine parity solution space. Every input bit becomes a linear form in the free bits plus a constant. Equal coefficient vectors denote equal or complementary input bits; a zero vector denotes a constant. Try an input bit as a selector, condition it to each value, and recompute these forms. Equal or complementary selector candidates induce the same split, so one representative is enough.

For each row count its distinct **nonconstant coefficient vectors**. If each row has at most two, represent each vector by a Boolean variable and enumerate the at most four value combinations in each row. Forbid each combination failing exact-one with a binary clause (a unit for one variable, or an immediate contradiction for zero). The result is a 2-SAT instance. Any satisfying original assignment respects all the aliases and passes all these tests. Conversely any 2-SAT model substituted back through the aliases satisfies every original exact-one row directly. No assumption of independence between different affine forms is required in this converse: the reconstructed assignment itself is the witness. A successful branch suffices for SAT; to certify UNSAT both values must be ruled out. Unresolved branches can fall back to the exact matching search. Trying all single input variables and computing the substitutions, row tests and 2-SAT solutions takes polynomial time. This recognizes a **subclass**.

In the cyclic family, the common c-bit occurs across all k positions and the two forms for each a,b pair merge after it is fixed. Each row then has just one nonconstant class. The implementation discovers a selector from the input; neither the names nor the cyclic structure are supplied to the recognizer. It decided both signs at all seven tested sizes, including k=40 with 120 variables and 2^41 parity candidates.

A separate connected obstruction shows why one selector does not suffice in general. Index variables by the nonzero vectors of GF(2)^d, and use one positive row (u,v,u+v) per two-dimensional plane. Writing y_u=1+x_u turns every parity equation into additivity; y extends to a linear functional by y_0=0. Thus the original forms are x_u=1+ℓ(u). Fixing x_s for any one nonzero s leaves coefficient vectors indexed modulo the span of s. For d≥3 choose u,v independent modulo that span: their row still has three distinct nonconstant forms for either selector value. Moreover every functional has a kernel of dimension at least two, hence some whole row is true in all three positions. These formulas are unsatisfiable. At d=4 this gives 15 variables and 35 triples, and every variable occurs seven times. The simple integer count 7 times the number of true variables equals 35 allows five true variables, so divisibility alone would also pass. The implementation returned unresolved in the single-selector step and correctly rejected using the fallback for d=3,4,5.

## Verification and reproduction

* `PNPSATMatchingCore.lean` verifies the incidence matching encoding and reconstruction, sign-flip identities, the full affine count on a finite cyclic index set, the signed contradiction, and the positive family classification. The general component projection proof is the spanning-tree argument above. The implementation and its runtime analysis are separate from the Lean certification.
* `pnp_matching_core.py` implements component projection, Gaussian elimination, general matching by blossom contraction, and witness decoding in standard Python. Unused variable names can be assigned arbitrarily. `solve(rows)` returns a witness dictionary or `None`. `try_affine_split` handles the polynomial subclass and `solve_adaptive` includes the fallback. The binary solver is reused from `pnp_joint_rewrite_check.py` in the same research directory.
* Run `python3 check_pnp_matching_core.py` beside the solver. Keep the existing `pnp_joint_rewrite_check.py` alongside these files. The independent oracles enumerate input assignments and compute graph matching cardinality by subset recursion. The tests compare the **entire** projected parity set as well as the SAT decision and decoded witness. The two exhaustive formula suites overlap; figures count suite entries.
* 12,091 exhaustive signed formula entries, 2,500 fixed-seed formula entries, all 33,868 labeled simple graphs on at most six vertices, and 500 larger fixed-seed graphs passed. The cyclic ranks were checked at k=3,4,5,8,12,20,40; exact solution counts were independently enumerated for k=3,4,5,8 (and against unrestricted assignments at k=3).
* A separate 16-row, 24-variable test really requires matching after the parity check. Start from a central clause vertex and three copies of K4. Subdivide one edge in each copy and join the subdivision vertex to the center. All clause vertices have degree three. Use one positive variable per edge and one triple per vertex. The connected graph has even order, satisfying its component parity equation. Removing the center leaves three odd components, each needing its own edge to the center in any perfect matching. The single center can serve only one. The solver rejects.
