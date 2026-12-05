# Hidden SAT, maximum deficiency, and CNF encodings with auxiliary variables

The target of the research is P versus NP. The results here concern an index-feedback protocol and a family of CNF encodings. They leave the target open.

## A parameter bound for the hidden search

A hidden formula on n Boolean variables has M indexed clauses. A truthful oracle either accepts a proposed assignment or returns an index of a clause it violates. The signs, literals and variables in that clause remain hidden. For a set A of labels let N(A) be the variables occurring in them, ignoring signs. Write k(F) for the maximum of |A| − |N(A)| over all A, including the empty set. Bipartite matching computes this number.

Keep an explicit superset Sᵢ of the possible hidden literals for every index. Initially every literal is possible. If the oracle rejects a model of S at label i, delete from Sᵢ every literal true under that model. Every hidden literal survives, hence every row set has at least as many neighbors in S as in F. This proves k(S) ≤ k(F) at every round. A model of S is therefore a legitimate next proposal and unsatisfiability of S certifies unsatisfiability of F. The previously verified learner makes at most M(n+1−w) rejections if each hidden clause contains at least w distinct literals. This includes arbitrary truthful choices of the rejected index.

Szeider's Theorem 4 supplies an explicit model-finding algorithm exponential in k and polynomial in input size. Before invoking it one can drop tautologies and select a representative of every repeated clause. Deleting labels preserves the model set in those two cases and cannot increase maximum deficiency. An empty clause gives an immediate negative verdict. Ignored variables in a returned model can be assigned arbitrarily. Thus the overall deterministic cost, charging polynomial work per oracle interaction apart from the oracle's own implementation, is 2^k times a polynomial in the dimensions. The solver need not know the hidden k. This bound gives polynomial time for k logarithmic in the input dimensions. Lean verifies the invariant and the protocol with an explicit bounded-deficiency model-finder as its hypothesis. The running time of the explicit model-finder comes from the paper.

For unit clauses, k is exactly M minus the number of distinct variable names used. When each name occurs at most twice, k counts the names used twice. This result bounds the cost without revealing which names repeat or their signs. In the previous cyclic reduction from m-clause CNF, both the explicit expansion and its chosen hidden unit witness have deficiency exactly m. Each copy occurs once among the selected cycle literals, and one additional choice per original clause occupies a separate layer.

## Why changing the equality mechanism cannot reduce that parameter

Let G(x,y) be any CNF with t visible bits x and arbitrarily many auxiliary bits y. Its visible relation R(x) says that some y satisfies G(x,y). Adjoin m labeled clauses involving only x. For an accepted input a, let c(a) be the fewest visible bits of a that have to be fixed to ensure acceptance for every completion. Then the raw labeled maximum deficiency k of the combined formula satisfies

    k + t ≥ m + c(a).

In particular, suppose a is accepted and flipping any one of its visible bits makes it impossible to extend to a model. Then c(a)=t and k≥m. Equality among two or more copies of each original bit has precisely this property. The cyclic construction attains the lower bound. An arbitrary existential implementation of the same copy relation, including one with many auxiliary witnesses per accepted word, cannot improve the raw parameter as long as all m outside clauses use only visible bits.

More generally, if the gadget and L of the visible-only original clauses survive as distinct rows in a larger formula, the maximum deficiency remains at least L. Other added rows can use auxiliaries. A redesign aiming for k must therefore rewrite or remove at least m−k of the original visible-only rows if it retains the equality relation as a distinct gadget. This necessary condition does not give a sufficient construction.

The general bound also explains a case that a single-flip test at one word misses. For the relation “at most one bit is true”, the all-zero word and all its single flips are accepted. Certifying the all-zero word still requires fixing all but one bit. Every existential encoding with m further visible-only clauses consequently has k≥m−1.

### Proof of the certificate bound

For a set B of gadget rows let h(B)=|B|−|Nᵧ(B)|, counting only auxiliary neighbors. The function h is supermodular because rows contribute additively and neighborhoods form unions.

1. If A maximizes h over all subsets of B, every U contained in B outside A has at least |U| auxiliary neighbors outside Nᵧ(A). This follows by comparing h(A∪U) with h(A). Hall's theorem assigns those rows distinct variables outside Nᵧ(A). A model of the auxiliary parts of A can therefore be extended to satisfy the auxiliary parts of B.
2. Start with a satisfiable row set H over auxiliary variables. Let disjoint groups of rows each make H unsatisfiable when added individually. Put d=max h(T) over T contained in H. By the first step, each single group together with H contains a witness with h at least d+1. Unite those witnesses, starting from a maximizer in H. Each new witness intersects the preceding union only in H, where h≤d. Supermodularity raises the lower bound by one at every addition.
3. At a fixed accepted a, the auxiliary parts of the rows with no true visible literal are satisfiable. Extend them to an inclusion-maximal satisfiable row set A. Every omitted row destroys A when added alone. Step 2 supplies B with h(B) at least the number of omitted rows. Each omitted row contains a visible literal true at a. Fix one such bit per omitted row. One auxiliary assignment satisfying A now works for **every** completion of these fixed bits. Hence h(B)≥c(a).
4. Take those rows B together with the m outside rows. Their variables belong to the t visible bits and Nᵧ(B). The definition of k gives the displayed inequality.

The last step uses the fact that outside rows contain only visible variables. If they instead use independent new variables, a matching can cover them independently. The bound also concerns the given row representation. Quotienting copies or jointly rewriting the original clauses can change that representation. No general time lower bound follows from a large k.

## Verification and complexity context

The finite theorems are in PNPSATDeficiency.lean and PNPSATProjection.lean. They import the previous protocol in PNPSATFeedback.lean. The Python cross-check uses brute force for small visible and auxiliary assignments, explicit enumeration of row subsets, and an independent augmenting-path matcher. Run it with Python 3.9 or later.

The clocked reduction in PNPSATFeedback.lean, strengthened here to the exact parameter m, also gives a conditional time comparison. A uniform deterministic hidden solver with a known time bound 2^o(k) times a fixed polynomial on satisfiable hidden unit instances of multiplicity at most two would decide ordinary 3-SAT in 2^o(m) times a polynomial. Run the simulator to that bound with k=m and check every output, also on negative inputs. The expansion is polynomial in n and m. By sparsification this would contradict the Exponential Time Hypothesis. This comparison uses the published sparsification theorem and an elementary runtime argument outside Lean. ETH is an assumption.

### References

- Stefan Szeider, “Minimal Unsatisfiable Formulas with Bounded Clause-Variable Difference are Fixed-Parameter Tractable”, JCSS 69 (2004), Theorem 4. [Paper](https://ac.tuwien.ac.at/files/pub/szeider-jcss-2004.pdf)
- Xiaohui Bei, Ning Chen and Shengyu Zhang, “On the Complexity of Trial and Error”. [Paper](https://arxiv.org/abs/1205.1183)
- Gábor Ivanyos et al., “On the Complexity of Trial and Error for Constraint Satisfaction Problems”. [Paper](https://arxiv.org/abs/1406.5336)
- Russell Impagliazzo, Ramamohan Paturi and Francis Zane, “Which Problems Have Strongly Exponential Complexity?”, JCSS 63 (2001), Corollary 2. [Paper](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/ImpagliazzoPaturiZane_2001_jcss.pdf)
