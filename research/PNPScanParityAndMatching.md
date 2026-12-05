# Two three-state scans: resolution, parity, and a matching algorithm

Research checkpoint for ComplexityTheory.P_ne_NP, 5 December 2026. Each scan reads all positions of the same existentially chosen binary word once, in its own explicitly listed order. An input row contains a coordinate and the two transitions on three states. The question is whether a common accepted word exists.

| Result | Scope |
| --- | --- |
| Ordinary DAG resolution takes exponentially many lines in the number of graph vertices. Polynomial calculus over the field of two elements takes linearly many lines of degree three. | Both bounds concern the same explicit trace CNFs on a family of three-state inputs. A spanning forest decides those inputs in linear graph time. |
| A common word can be found with at most $2^c$ perfect-matching computations. | One scan checks signed symmetric triples with a reset after each triple. The other checks a partition into equal pairs. The algorithm obtains the constraints directly from the raw transition tables. |
| A uniform $(2-\varepsilon)^c\operatorname{poly}(N)$ decision algorithm would refute SETH. | The reduction preserves the number of used original SAT variables as the number $c$ of connected sets of exceptional equality triples. |
| No finite matching gadget can realize the all-equal triple by the covered/exposed status of three terminals, even with optional hidden terminals. | This rules out a particular local replacement. Global algorithms can use other representations. |

The full separation of P from NP remains open. The first result explains how two proof systems behave on the very same formulas. The second isolates the possible cost of a specific type of constraint. Only the base-two lower bound invokes the Strong Exponential Time Hypothesis.

## 1. The original trace CNF can require exponential resolution

Take any connected cubic simple graph on $v$ vertices. Give each vertex a Boolean charge and each incidence a word coordinate. There are $m=3v$ coordinates. Scan A groups them by vertex and checks that the XOR of its three inputs equals the charge. Scan B groups them by edge and checks that its two copies agree. The states are even, odd and dead. At each block’s last bit, a successful check resets to even, and a failed check goes to the absorbing dead state. The initial and sole accepting state is even.

The earlier canonical encoder allocates three one-hot state bits at each of the $m+1$ boundaries of both scans. It includes a three-literal positive clause and three pairwise exclusions per boundary, six guarded transition clauses per row and endpoint tests. It has $7m+6$ variables and $20m+16$ clauses. These are precisely the input clauses for both proof systems below. [Encoder](scan_rows_to_3sat.py)

**Resolution transfer.** Replace the two word coordinates of each edge by one source edge variable. At block boundaries set the flags to live-even. Set all dead flags to false. Inside each block replace the odd flag after its first bit by that edge literal, and the even flag by its negation. Inside a vertex block replace the odd flag after the second bit by the charge XOR the *last* edge bit. A fixed charge makes this a single signed literal. The last choice makes the third transition automatic and moves the vertex constraint to the second transition. After removing false constants and tautologies the surviving clauses are exactly the four forbidden assignments for each vertex’s ternary parity equation. The equality scan contributes only tautologies.

This substitution does not require the formulas to have a satisfying assignment. To transfer an arbitrary resolution DAG, discard any line with a tautological image. Represent each remaining line by an already derived subclause of its image. At a resolution step the pivot can become a constant, can coincide with a context literal, or can remain fresh. In the first two cases a surviving parent suffices whenever the pivot has become forced. In the remaining case resolve the two surviving subclauses if they still contain opposite pivots, and otherwise reuse a parent. At most one ordinary resolution line per source line is needed. The empty clause remains empty.

Lean proves this for shared DAGs and signed substitutions. The global specialization numbers each incidence and each state at a joint boundary consistently across adjacent blocks. Its source schema even permits endpoint tests at every block. The ordinary trace uses a subset of this schema. Every clean projected input has a Tseitin axiom as a subclause. [Global theorem](PNPScanTseitinGraph.lean) · [DAG transport](PNPScanResolutionMap.lean)

For connected cubic expanders with odd total charge, the Tseitin resolution lower bound now gives $2^{\Omega(v)}$ lines for the scan trace. The scan table occupies $N=\Theta(v\log v)$ bits in the previous fixed-width format, so this is $2^{\Omega(N/\log N)}$. The cited graph lower bound is an external theorem. [Ben-Sasson and Wigderson, Section 4.1, Corollary 4.5](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/B-SW99/bw00journal.pdf)

## 2. A degree-three refutation of those same input clauses

A common word exists exactly when every connected component has even total charge. Every chosen edge contributes at both endpoints. Conversely, root a spanning tree of each component, set the other edges to zero, and process children before their parent. Select the parent edge if its child still needs odd parity; propagate that choice to the parent. The residual demand at the root is the total component charge. The procedure produces either a common word or a particular odd component, including the case of two odd components with even total charge. [Implementation](scan_tseitin_graph.py)

The polynomial-calculus generator works over $\mathbb F_2$ in an ordinary polynomial ring. It never silently replaces $x^2$ by $x$. A CNF clause supplies its falsification polynomial equal to zero; padding that repeats a literal represents one literal of the clause. Each further line is either the sum of two earlier lines or one earlier line multiplied by a variable. No extension variables, Boolean reductions or extra parity axioms are supplied. [Generator and independent instruction replay](scan_parity_calculus.py)

* Let $D_i,Z_i,O_i$ denote dead, even and odd at boundary $i$. The final test supplies $D_m=0$. Adding both dead-to-dead transition polynomials and $D_iD_{i+1}$, available from $D_{i+1}=0$, gives $D_i=0$. From the positive one-hot clause, the three pairwise exclusions, $Z_iO_iD_i$ and $D_i$ obtain $1+Z_i+O_i=0$.
* A row selection term is $t=S_qg_b$, where $g_1=x$ and $g_0=1+x$. A transition to even gives $t(1+Z_{i+1})=0$. Adding $t(1+Z_{i+1}+O_{i+1})$ yields $tO_{i+1}=0$. A transition to odd already gives $t(1+O_{i+1})=0$. A transition to dead gives $t=0$ using the derived dead unit. Every multiplication here is implemented with single-variable steps and additions. The largest degree is three.
* Summing the four live selectors and using the partition gives $O_i+x+O_{i+1}+c_i=0$. Here $c_i$ is zero except at the last row of a charged vertex. A reset also yields $O_{i+1}=0$. Sum the row relations for the vertex and edge blocks of one odd component, adding the zero odd flags on its block boundaries. Every internal flag and every incidence bit cancels in pairs. The remaining equation is $1=0$.

There are constantly many bounded-support steps per row. The final balanced summation has linearly many inference lines and $O(v\log(v+2))$ total monomial occurrences including all intermediate sums. Degree three is optimal on these unsatisfiable encodings. Every distinct three-variable transition clause and every positive one-hot clause has polynomial degree three. All input clauses of degree at most two are jointly satisfied by setting only the two initial even flags to one and all remaining variables to zero. This also satisfies any ordinary Boolean axioms. Addition and multiplication by a variable preserve vanishing at that assignment, which rules out a degree-two refutation. [Lean polynomial identities](PNPScanParityIdentities.lean)

## 3. Recognizing the signed symmetric subclass

The first scan resets after each three-row block and rejects permanently on failure. The second enforces equality on disjoint two-row blocks and resets. Both start and accept in state zero; state two is absorbing. Check those promises directly from the two tables. For a triple, enumerate its eight input words and eight candidate choices of port signs. After these possible input negations its acceptance depends only on the count of ones, with allowed counts $D\subseteq\{0,1,2,3\}$. This membership test needs constant work per triple apart from the initial validation of the coordinate orders.

To determine which count rules fit, write the four membership bits as $f_0,f_1,f_2,f_3$. After two inputs the one-bit suffix functions are $(f_j,f_{j+1})$ for $j=0,1,2$. Every distinct nonzero function needs a different live state. Conversely, use dead for a zero suffix function and a live state for every nonzero residual function at each depth. Before the second bit there are at most two prefixes. This exactly excludes $D=\{1,2\},\{0,1,3\},\{0,2,3\}$. Among the thirteen remaining rules, the nonempty ones are intervals or parity intervals except for $D=\{0,3\}$, the all-equal triple. Its truth table has precisely two accepted, complementary words, which identifies it independently of the sign choice. [Finite classification](PNPScanSignedFactors.lean)

Treat equality pairs as edges and triples as vertices. At an all-equal vertex, one orientation bit fixes all three signed port bits. If two such vertices are joined, the connecting edge fixes the XOR of their orientations. Propagate offsets along these edges. A conflicting cycle rejects the instance. Each consistent connected component now has one free bit, even if it contains arbitrarily many triples. Let $c$ be the number of these components, counting isolated all-equal vertices. Branch on their orientations and replace each exceptional degree set by the singleton $\{0\}$ or $\{3\}$ it selects.

For every original edge introduce a middle vertex and two half-edges. Give the middle vertex allowed degrees $\{0,2\}$ for identical endpoint signs or $\{1\}$ for opposite signs. This enforces a single unsigned word bit shared between its two ends. Half-edge selections at each triple count the signed bits. The construction also accommodates loops and parallel edges in the graph on triples.

**One perfect matching per orientation.** Create one terminal per end of each half-edge and join the two corresponding terminals. If this link is used the half-edge is absent; otherwise both terminals must match locally to slots. For a vertex with minimum $a$ and maximum $b$ create $b$ slots adjacent to all its incidence terminals. Its first $a$ slots must match terminals. For a parity interval join the remaining slots in a private clique. Their unused number must then be even. For an ordinary interval place the optional slots in a single global clique across these vertices. Add one dummy vertex to that clique if the total number of slots is odd. The sum of selected degrees is even and every private surplus is even, so the global surplus plus the dummy is always even. Any eligible factor therefore completes to a perfect matching. Conversely every perfect matching realizes all its degree bounds, and decoding its links recovers a common accepted word. An empty degree set rejects immediately.

The graph has linearly many vertices and at most quadratically many edges. Edmonds’ algorithm gives total deterministic time $2^c\operatorname{poly}(N)$. This is an application of ordinary matching to the scanner format. Related polynomial degree-list algorithms are known for a wider general-factor setting. [Raw-table solver](scan_symmetric_matching.py) · [Edmonds, *Paths, Trees, and Flowers*](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/paths-trees-and-flowers/08B492B72322C4130AE800C0610E0E21) · [Cornuéjols, *General factors of graphs*](https://www.sciencedirect.com/science/article/pii/0095895688900688)

### Why the all-equal block resists local replacement

Allow an arbitrary finite graph, three designated terminals and any number of hidden terminals that may remain exposed. Suppose one allowed matching exposes all three visible terminals and another covers all three. In their union consider the connected component of the first visible terminal. It has maximum degree two. Each visible terminal inside it has degree one, so at most two visible terminals lie there. To see the bound, a connected graph on $t$ vertices has at least $t-1$ edges; three vertices of degree at most one with all other degrees at most two would give total degree at most $2t-3$. Swap the two matchings on this whole component. The resulting matching still obeys every allowed local edge and exposure rule. It covers the first terminal and leaves at least one other visible terminal exposed. This excludes the relation whose only possibilities are all three covered or all three exposed. The theorem concerns this one-terminal-per-bit interface. [Lean proof for arbitrary finite gadgets](PNPScanMatchingObstruction.lean)

### A tight conditional dependence on the number of components

Start with a CNF on $n$ occurring variables. Empty clauses and an empty conjunction are immediate. Otherwise copy the clauses three times so each original variable appears at least three times. Pad short clauses by repeating the final literal. Split each long clause into a chain of signed ternary ORs with fresh carry variables. Each carry occurs twice, once positively and once negatively. Its existential elimination joins the left and right disjunctions; iterate this identity for the whole chain. Each OR is a resettable three-state triple.

Connect the two ports for each carry directly with one equality pair. For each original variable make a cycle with one all-equal vertex per occurrence. Each such vertex uses two ports for its cycle and its third for the occurrence. The input signs stay at the OR vertices. The equality triples thus have exactly **one connected component per original variable** and none per carry. A satisfying assignment extends to a common scan word, and conversely every common scan word projects to a satisfying assignment. Instance size is polynomial in the CNF description, also for unbounded clause width.

A decision algorithm running in $O((2-\varepsilon)^c\operatorname{poly}(N))$ for some fixed $0<\varepsilon<1$ would solve every fixed-width $k$-SAT problem with the same base improvement in the number of original variables. This contradicts SETH. Consequently its truth would make the base two optimal on the recognized scan class, even for algorithms that never use matching. The reduction also establishes ordinary NP-completeness of this subclass unconditionally. These statements leave the truth of SETH open. [SETH formulation](https://people.csail.mit.edu/virgi/6.1420/lecture1.pdf) · [Impagliazzo and Paturi, *On the Complexity of k-SAT*](https://www.sciencedirect.com/science/article/pii/S0022000000917276)

## Checks and reproducibility

Lean 4.33.1 checks signed resolution transport, the global graph schema and its finite local inputs, the polynomial identities and telescoping, finite degree-mask and carry lemmas, and the matching obstruction. The graph expansion lower bound, polynomial-time matching theorem, whole algorithm and asymptotic reductions use the written proofs and cited results. The Python proof checker replays each emitted polynomial instruction from the unchanged CNF.

- 33 graphical scan pairs, 25,008 canonical clauses and 65,536 explicit word evaluations. All 17 generated refutations replayed with degree three. The largest tested graph had 64 vertices. Its proof had 15,005 lines and 42,313 monomial occurrences. Corrupting the concluding instruction was detected.
- 1,392 matching decisions cross-checked against complete enumeration of edge words, including signed ports, loops and inconsistent equality cycles. Witnesses were executed on both raw tables. All 16 degree masks were tested under every sign choice.
- 16 source CNFs through width nine checked for decision and original-variable component count. Of 4,232 small matching-gadget cases, 1,403 allowed both extreme signatures. Each of these also allowed a mixed signature.

Use the prior fixed-width trace encoder in the same research directory. With RESEARCH set to its absolute path, run the following from the pinned formal-conjectures checkout inside a shell started by `lake env bash`. The matching tests use NetworkX 3.2.1, which supplies the blossom algorithm.

```bash
set -eu
build=$(mktemp -d)
export LEAN_PATH="$build:${LEAN_PATH:-}"
mods="PNPScanResolutionMap PNPScanTseitinBlocks PNPScanTseitinGraph PNPScanParityIdentities PNPScanSignedFactors PNPScanMatchingObstruction"
for mod in $mods
do
  lean -t0 --root="$RESEARCH" -o "$build/$mod.olean" "$RESEARCH/$mod.lean"
done
leanchecker -v $mods
python3 "$RESEARCH/check_scan_tseitin.py"
python3 "$RESEARCH/check_scan_symmetric_matching.py"
```
