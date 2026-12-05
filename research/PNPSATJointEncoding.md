# Joint clause rewrites in the hidden SAT reduction

The question after [the preceding analysis](PNPSATDeficiency.md) was whether rewriting all original clauses together could lower the maximum deficiency of the reduction. A full rectangle of clauses admits such a rewrite. A certificate argument gives an obstruction for general assignment-preserving rewrites, even when every original clause is replaced. Eliminating variables with a decoder changes the scope of that obstruction. These results leave P versus NP open.

## A rectangle of 100 clauses has a rewrite of deficiency 19

Take all p·q clauses (Lᵢ ∨ Rⱼ), with p,q≥1. Each Lᵢ and Rⱼ is a literal. Equivalence is required on each assignment, and the block may appear with other conditions on the original variables. The block holds when either all left literals or all right literals are true. Bounded Variable Addition implements this identity using one selector. On the input with all left literals true and all right literals false, that selector must witness every right clause. This exceeds the previous hidden-unit promise when q>2.

Use p+q flag variables s₁,…,sₚ₊q. Add Lᵢ ∨ sᵢ on the left, ¬sₚ₊ⱼ ∨ Rⱼ on the right, and sᵢ → sᵢ₊₁ between consecutive flags. If any left literal fails, its flag becomes true and forces every right literal to hold. If an entire side holds, one constant flag assignment satisfies the chain. For the copy reduction allocate one visible layer per port and retain the cyclic equality rows on copies of each original variable.

The resulting raw maximum deficiency is exactly p+q−1. For the hidden transfer choose one true literal per row. The visible equality links use every copy name once. Each port chooses its flag if its flag literal is true, or its own visible copy otherwise. With constant flags, the implication links use every flag except one, each once. The endpoint port covers the omitted flag. Port rows have distinct flags and visible layers. All names are therefore covered and each is selected at most twice. Counting the rows and names gives exactly p+q−1 double uses. This proves the parameter bound for both the explicit formula and its honest hidden-unit certificate. The construction permits repeated and oppositely signed literals on the visible sides.

In a 10 by 10 rectangle, the previous per-clause construction has deficiency 100. The new one has deficiency 19. These figures measure unmatched clauses, not elapsed time or the total number of rows. The new encoding has 20 port rows and 19 flag links in addition to its visible equality links.

### Optimality for networks of plain implications

Consider networks with one flag literal per visible port, any number of auxiliary Boolean flags, and directed implications between flags. For independent visible port literals, each left flag must reach every right flag. Otherwise set the corresponding two visible literals false and all others true; making exactly the flags reachable from that left flag true erroneously satisfies the encoding. With both sides nonempty, all port flags lie in one undirected connected component. If that component uses t flags, it has at least t−1 implication rows. Select all port rows and the implication rows in that component. Their auxiliary neighborhood has at most t names, so their auxiliary deficiency is at least p+q−1. Other components cannot remove this witness. The chain attains the bound. The formal lemmas check reachability necessity and the bound on a connected network. Duplicate links and loops are harmless. This connectivity proof uses the syntax of an implication network. The next argument removes that restriction.

## Optimality even for arbitrary signed existential CNF

For independent visible literals, p+q−1 is also the best possible deficiency for **any** external CNF that preserves the rectangle predicate on consistent copies behind the anchors. Auxiliary variables, negative literals, wide clauses and completely different joint rewrites are allowed. The sharp value for 10 by 10 is 19. For 2 by 2 it is 3. This statement measures the auxiliary deficiency of the external encoding, which becomes its raw deficiency in the anchored construction. Dropping the anchors changes the raw-parameter question.

The more general lower bound uses pairwise incompatibilities. Pick one setting for each of t original variables. Suppose every individual setting occurs in an accepted word. Join two settings by an edge when no accepted word realizes them simultaneously. If this graph is connected, every pointwise existential encoding has auxiliary deficiency at least t−1. For the rectangle, take the setting false at each independent positive literal. Every cross pair is incompatible and every singleton is feasible. Negated independent literals can be handled by reversing the selected settings.

To see the bound, rename the copies to their original variables inside the external encoding. Treat these original bits as auxiliary and add one unit row, called a pin, per bit encoding the selected setting. The maximum deficiency of this enlarged row system is exactly the original auxiliary deficiency: each pin can use its own variable. The internal rows plus a single pin are satisfiable. The internal rows plus two adjacent pins are unsatisfiable.

For a row set S write h(S)=|S|−|N(S)|, with signed integer subtraction. If a smaller satisfiable set B lies in an unsatisfiable set T, there is a subset U of T with h(U) strictly larger than the maximum of h on all subsets of B. Otherwise a maximizer inside B is also a maximizer inside T: Hall matches all other rows outside its variable neighborhood, extending a model to T. Now order the pins along a rooted spanning tree, with the parent first. Suppose a witness S already uses only earlier pins. Take B to be the internal rows plus the parent pin and T to include the new child as well. Then S∩U is contained in B. Supermodularity of h gives h(S∪U)≥h(S)+1. Every pin after the root therefore supplies one unit of deficiency. This proof covers unboundedly many auxiliary variables and distinguishable row labels. PNPSATCoverLower.lean verifies it for an explicit parent order and specializes it to rectangles.

A separate finite synthesis program also searched for a 2-by-2 encoding at deficiency 2 using up to two auxiliary bits. It examined all 1, 64 and 4,096 normalized choices of witnesses for the seven accepted visible words at the three auxiliary budgets. For an auxiliary budget of a bits, deficiency at most two allows at most a+2 labeled rows. Duplicate clauses and tautologies can be discarded. Given the witnesses, it exhaustively covers all extensions of rejected words with eligible clauses and checks Hall's bound on the auxiliary supports. One may strengthen a clause by dropping visible literals without changing auxiliary supports, provided each selected witness survives. The search found no encoding. The general proof above establishes impossibility without that auxiliary budget.

## An obstruction even after all original clauses are rewritten

For indexed clauses F, write k(F) for the maximum over row subsets B of |B|−|N(B)|, where N(B) consists of all variable names in these rows. For an external encoding H on visible copies and auxiliary variables, let H_aux retain only the auxiliary literals in each row, keeping even the empty rows. With one visible-only anchoring row per visible variable containing that variable, including the cyclic copy construction, the exact identity is

    k(anchors ∧ H) = k(H_aux).

For the upper bound, each selected anchor row has its own visible neighbor and the remaining rows have their auxiliary neighbors. For the lower bound, take all the anchors together with a maximizing set of external rows. This works for arbitrary signed external clauses.

Suppose H, restricted to consistent copies and existentially quantified over its auxiliary variables, implements a predicate R pointwise. At each accepted input a, let c(a) be the fewest original bits one must fix to guarantee R on every completion. The previous uniform-certificate lemma yields a certificate on the copies with a single auxiliary witness. Mapping the fixed copy names back to original bits can only decrease the certificate size. Consequently the raw deficiency of the rewrite is at least c(a). This uses no retained original clauses.

There is also a version with arbitrary existential equality wiring. It suffices that the wiring has one accepted visible input whose every single-bit flip has no extension. Its rows then supply an auxiliary-excess witness at least as large as the number of visible bits. Combining this row set with the external certificate witness proves the same lower bound. If wiring and external constraints share auxiliary names, the assumption about H concerns its own existential projection on consistent copies. A compiler whose semantics depends only on a coupled witness need not meet that assumption.

For a positive exact-one formula in which every original variable occurs, flipping any single variable of a satisfying assignment destroys at least one exact-one condition. Its certificate therefore fixes all n original bits. Every simultaneous rewrite in the stated class has deficiency at least n on these satisfiable inputs. This rules out a uniformly logarithmic deficiency on families of polynomial size in n in this architecture. The bound concerns raw labeled incidence. It places no lower bound on the running time of unrestricted SAT algorithms.

## A constructive alternative using variable elimination

In a signed exact-one triple, suppose one literal uses a bit occurring nowhere else. Project out that bit. The other two literals cannot both be true, a binary clause. Conversely this binary condition uniquely determines the deleted bit, including its sign. Select one such private bit per eligible row. In each of h remaining triples add the three binary exclusions for pairs of literals, then try one of the three positions as a required true literal. Each branch is an ordinary 2-SAT instance, and the deleted coordinates can be reconstructed after finding a model. The number of branches is at most 3ʰ. With h=0 one 2-SAT call suffices for either a positive or a negative answer. This routine makes no general bound on h. For instance, any number of disjoint copies of the three triples abc, abd, acd have no private bit at all and admit the assignment a=true, b=c=d=false in each copy.

## Reproduction

The proofs use Lean 4.33.1 with the project's pinned formal-conjectures environment. Compile the dependencies in the research directory in order: PNPCounterexampleSearch, PNPSATFeedback, PNPSATDeficiency, PNPSATProjection, PNPSATJointEncoding, then PNPSATRectangle, PNPSATPrivateTriples and PNPSATCoverLower. The four modules from this run include axiom reports. The timing guarantee for binary SAT comes from its published algorithm, outside the finite Lean statements.

Run the standalone reference implementation and exhaustive comparisons with Python 3.9 or later.

```sh
python3 research/pnp_joint_rewrite_check.py
python3 research/pnp_rectangle_synthesis.py
```

The check compares 912 signed rectangle encodings against their original clauses, tests all 5,184 three-flag networks with two ports per side, and checks 3,304 joint rewriting instances. It also checks 88,642 existential CNF encodings on three visible and one auxiliary bit, including 11,648 connected choices of simultaneously tested pins. It runs the decoder on all 41,449 sets of at most four distinct signed triples on four variables and compares against exhaustive truth-table search. Additional tests cover repeated literals, a missing rectangle edge, and an unsatisfiable instance whose triples all have private variables.

### Sources

- Manthey, Heule and Biere, *Automated Reencoding of Boolean Formulas*, HVC 2012. Theorem 1 gives the one-selector rectangle rewrite. [Paper](https://cca.informatik.uni-freiburg.de/papers/MantheyHeuleBiere-HVC12.pdf)
- Szeider, *Minimal Unsatisfiable Formulas with Bounded Clause-Variable Difference are Fixed-Parameter Tractable*, JCSS 2004. Theorem 4 gives explicit SAT search in single-exponential time in maximum deficiency with polynomial overhead. [Paper](https://ac.tuwien.ac.at/files/pub/szeider-jcss-2004.pdf)
- Schaefer, *The Complexity of Satisfiability Problems*, STOC 1978. The general one-in-three satisfiability problem is NP-complete. [Paper](https://doi.org/10.1145/800133.804350)
- Aspvall, Plass and Tarjan, *A linear-time algorithm for testing the truth of certain quantified Boolean formulas*, IPL 1979. [Paper](https://doi.org/10.1016/0020-0190(79)90002-4)
