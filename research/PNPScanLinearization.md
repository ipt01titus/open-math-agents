# Exact parity decision trees for a family of three-state scan inputs

Research checkpoint for `ComplexityTheory.P_ne_NP`, 5 December 2026. A scan reads every bit of a common existentially chosen word once, in its own order, updating one of three states using explicit row tables. The decision input consists of the two scans. This report studies whether the binary cases in the preceding matching algorithm can be combined by linear algebra. The unrestricted P versus NP problem is open. [Previous checkpoint](PNPScanParityAndMatching.md) · [Problem](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP)

## 1. An exact lower bound on mixed yes/no decision inputs

For each finite simple graph $G=(V,E)$ let $n=|V|$, $e=|E|$, and let $\tau$ be the minimum number of vertices meeting every edge. Define
$$R_G=\{(x,z)\in\mathbb F_2^{n+e}: z_{ij}=x_ix_j\text{ for every }ij\in E\}.$$
There is a fixed-length family of actual scanner descriptions parameterized injectively and affinely by $(x,z)$. Its yes inputs are exactly $R_G$. A parity query asks for the XOR of any subset of bits in the description. The following optima hold on this promise.

| Resource | Exact optimum |
| --- | --- |
| Accepting leaves of an adaptive deterministic parity decision tree | $2^\tau$ |
| Worst-case adaptive parity queries, and minimum achievable length of every yes path | $e+\tau$ |
| Nonadaptive parity queries, allowing arbitrary decoding of the answers | $e+$ number of nonisolated vertices |
| Affine pieces covering exactly the yes inputs, allowing arbitrary existential binary linear auxiliaries separately in each piece | $2^\tau$ |

**Constructing the input.** First build two scans whose joint words encode $R_G$. For each edge impose the three clauses expressing $z=x_i\land x_j$. Add a tautology per isolated vertex so its bit occurs. Triplicate the clauses and repeat the last literal of a short clause to fill a triple. Scan A checks signed OR triples and all-equal triples. Scan B checks equality in pairs. For each variable, create one all-equal triple per occurrence. Link the first port to the clause occurrence, and connect the remaining two ports cyclically among that variable's triples. These pairs partition the coordinates. Every accepted word is uniquely specified by its variable values. The one-bit incidence and clause ports carry copies of the raw variables, with signs implemented inside the OR verifier. This is the arity-three case of the previous compiler. [Original compiler](scan_symmetric_matching.py)

Now choose one equality pair per variable. Replace its two-row table in B by the table accepting only $(p,p)$ for that variable's input parameter $p$. Each successful pair resets, and failure is absorbing. The modified check still enforces equality. Thus the cycles force exactly the supplied values and a common word exists precisely for parameters in $R_G$. Each physical transition-field bit depends on at most one parameter, so it is constant, a parameter, or its complement. At least one field bit changes for each parameter because its two pin tables accept different relations. The changing locations for distinct parameters are disjoint. This gives both an affine embedding and a coordinate decoder. Both scan orders and all headers are fixed. The construction uses $O(n+e)$ rows, with $O((n+e)\log(n+e+2))$ bits in the indexed representation. [Raw graph and pin constructors](scan_linearization_graphs.py)

**Maximum size of an affine piece.** Write $\alpha=n-\tau$, the maximum independent-set size. Project an affine piece contained in $R_G$ onto the $x$ coordinates, giving an affine space $A$ with the same size, since $z$ is determined. Take a smallest coordinate set $S$ distinguishing all points of $A$. Its restriction map is injective, so $|A|\le 2^{|S|}$. In fact $S$ is independent. If $i,j\in S$ were adjacent, minimality gives a difference direction $u$ on $A$ with $(u_i,u_j)=(1,0)$ and another $v$ with $(v_i,v_j)=(0,1)$. For any $a\in A$, the four corners $a,a+u,a+v,a+u+v$ belong to $A$. The XOR of their $ij$-products is $u_iv_j+u_jv_i=1$. An affine output coordinate has XOR zero on those corners. This proves $|A|\le 2^\alpha$. The argument in Lean uses closure under ternary XOR and directly extracts the independent separating set. [Formal proofs](PNPScanProductCover.lean)

There are $2^n$ yes assignments. Hence even an overlapping affine cover needs at least $2^{n-\alpha}=2^\tau$ pieces. Projection of an affine system with extra binary variables is still affine. Conversely, fix the bits of a minimum vertex cover. Every edge now has a fixed endpoint, and its product constraint becomes affine. The $2^\tau$ slices attain the lower bound. On the original unpinned scan pair, this is also the exact cost of covering its entire feasible orientation or word relation with affine systems.

**From descriptions to depth.** On any yes path of length $d$, the parity answers give at most $d$ independent affine equations on the original $n+e$ parameters, even when the questions were chosen adaptively. A nonempty leaf thus contains at least $2^{n+e-d}$ points. The bound just proved gives $d\ge e+\tau$. The upper bound asks for the cover bits and then asks one parity question per edge to check its product equation. Its $2^\tau$ possible cover assignments each yield exactly one accepting leaf. The proof uses a fixed graph and a preselected optimal cover. It asserts an optimal decision tree for the promise and supplies no polynomial-time minimum-cover algorithm on a varying graph.

For nonadaptive questions, the kernel of the query matrix must act by translations preserving $R_G$. Translating by $(u,v)$ changes the product at $ij$ by $u_i x_j+u_j x_i+u_i u_j$. For this to be the constant $v_{ij}$ for every $x$, both endpoint shifts and the edge shift have to vanish. Exactly the isolated-vertex bits remain free. Rank-nullity gives the claimed lower bound, attained by reading all other bits.

**An explicit obstruction to the runtime argument.** Take $r$ disjoint edges. Every parity tree has at least $2^r$ accepting leaves. Exactly $2r$ adaptive queries suffice. On each edge query $x_i$, then query $z_{ij}$ if the answer was zero or $y_j\oplus z_{ij}$ if it was one (here $y_j$ denotes the other endpoint bit). A nonzero second answer rejects. For both successful cases go to the same next edge. The resulting branching program has $3r$ query nodes and two terminal nodes. The example is an unconditional bound on the size of parity trees for actual mixed yes/no inputs, and it has a linear-size program. A lower bound for all deterministic polynomial-time algorithms would have to survive such shared continuations and arbitrary computations.

## 2. A quadratic solver for arbitrary scan pairs

Encode states $0,1,2$ by $(0,0),(1,0),(0,1)$. Every one-bit function on these states is the restriction of the affine polynomial
$$L_f(a,b)=f(0)+(f(0)+f(1))a+(f(0)+f(2))b.$$
For a transition output bit use one interpolation $L_0,L_1$ for each possible input bit. Its next-state equation is $y=L_0+x(L_0+L_1)$. The initial state is given and each final acceptance predicate is affine on the three codes. Thus a pair on $m$ word positions has $5m$ Boolean variables, $4m$ quadratic-or-linear transition equations and two final equations. Induction along each order forces the actual unique trace for any accepted word, including zero-length inputs. The unused fourth state code cannot be reached. [Formal trace equivalence](PNPScanQuadraticTrace.lean)

The implementation eliminates discovered linear consequences, including cancellations of quadratic monomials between equations. It parametrizes the affine solution space and repeats when its dimension drops. For each remaining quadratic $q$ its polar form is $B_q(u,v)=q(o)+q(o+u)+q(o+v)+q(o+u+v)$, independent of $o$. On a common subspace $U$ on which all $B_q$ vanish, every $q$ is affine on every coset $o+U$. Values at $o$ and at $o+u_i$ for a basis of $U$ give all coefficients. Gaussian elimination per coset either finds a word or excludes that coset. [Formal mixed differences and coset equations](PNPScanPolarCosets.lean) · [Implementation](scan_quadratic_joint.py)

One polynomial-time seed for $U$ is the kernel of the projection of the surviving directions onto the original word bits. All initial quadratic monomials multiply a word bit by a state bit, so the polar forms vanish on that kernel. This remains true under row combinations and affine substitution. Extend the seed by vectors in its common orthogonal space that increase its dimension, recomputing that space by linear equations. The implementation also tries an empty seed and takes the larger result. For the subspace actually found, $h=\operatorname{codim}U\le m$, and the runtime is $2^h\operatorname{poly}(N)$ for description length $N$. The extension algorithm produces an inclusion-maximal space, with no claim of maximum dimension. Cover counting in Section 1 shows that any quadratic lift projecting exactly to the unpinned graph orientation relation and linearized on every coset of a common subspace needs $h\ge \tau$.

## 3. Exponential real linear formulations even without orientation branching

A separate construction handles perfect matchings of a simple graph with even order and positive minimum degree. At each vertex order its incident edge bits $b_1,\ldots,b_d$. Set $s_0=1$, $s_d=0$. Enforce one signed EXACT1 triple per incidence,
$$(1-s_{j-1})+b_j+s_j=1$$
over ordinary integers. Internally pair a carry with its next copy, using a negative sign at the incoming port. At the first incidence supply a pinned positive zero as its incoming literal. A single all-zero triple per vertex pins that port and the last carry to zero. Pair spare zero ports between vertices, and pair the two incidences of every edge. Scanner A now has only signed EXACT1 and zero triples. Scanner B comprises equality pairs. The earlier solver recognizes zero all-equal orientation components, and can decide these instances with one matching call. [Formal recurrence](PNPScanMatchingCarry.lean) · [Scanner construction and affine lift](scan_linearization_graphs.py)

The recurrence gives $s_j=1-\sum_{k\le j} b_k$. It forces exactly one selected edge per vertex, and every perfect matching extends uniquely to legal carries. Each word coordinate is real-affine in the edge indicators on matchings, and reading one coordinate per edge gives the inverse. The accepted-word polytope and the perfect matching polytope are therefore affinely isomorphic. For $K_{2t}$ the input has $\Theta(t^2)$ rows. Rothvoß's theorem implies $2^{\Omega(t)}$ inequalities in every exact extended linear formulation over the reals. Any linear objective on these words still reduces to weighted perfect matching. Likewise the unpinned product family on $K_n$ realizes the correlation polytope, with a known lower bound of $1.5^n$ inequalities. These literature theorems are used as external results. [Rothvoß](https://arxiv.org/abs/1311.2369) · [Kaibel and Weltge](https://arxiv.org/abs/1307.3543)

There is also a finite-field bound on the matching example. On $K_{2t}$ the maximum dimension of any affine subspace of perfect matchings over $\mathbb F_2$ is $\lfloor t/2\rfloor$. At a vertex the local projections are unit vectors. Three different incident choices would give a ternary XOR of weight three, impossible inside a patch. The union of edges used by a nonempty patch therefore has maximum degree two. A path component has a unique perfect matching, so every path in this union is a single fixed edge. Each remaining component is an even cycle of length at least four, affording two choices. At most $\lfloor t/2\rfloor$ cycles fit. Disjoint four-cycles plus a remaining edge when needed attain the bound. Thus an exact affine cover needs at least $(2t-1)!!/2^{\lfloor t/2\rfloor}$ pieces for $t\ge1$. The inverse and forward carry maps also work over $\mathbb F_2$ on the feasible points.

## Verification and reproduction

Lean 4.33.1 with the project's pinned Mathlib checks four modules. The product-cover module proves the independent separating-set bound, its transfer through a projection, the matching upper and lower cover bounds, and the rank-nullity step for a consistent accepting parity path. The other modules prove trace uniqueness and joint acceptance, validity of coset linearization, and the exact vertex carry recurrence. The graph-to-row compilers, the optimal decision tree construction, the nonadaptive period argument, and the polytope transfers are justified above. They are outside the end-to-end Lean statements.

Run the suite in this directory with Python 3 and NetworkX 3.2.1. Supply a CaDiCaL binary to enable independent SAT checks on the full explicit trace encodings. Each of those calls leaves the word and all state variables free.

```sh
python3 check_scan_linearization.py --cadical /path/to/cadical
```

| Check | Reproduced result |
| --- | --- |
| Gaussian elimination versus enumeration | 800 systems |
| Arbitrary scan pairs versus all words | 800 pairs, 443 yes and 357 no |
| Full trace assignments, including invalid state codes | 16,912 compared |
| Random cases with $0<h<m$ | 324 yes and 7 no |
| Exact affine set-cover optimum on every labeled graph of order 0 through 4 | 76 graphs, 11,895 tested orientation assignments |
| Independent minimax over all adaptive parity questions on graphs of order 0 through 3 | All 12 graphs agree with $e+\tau$ |
| Full trace CNFs on pinned scanner inputs | 231 descriptions, 75 SAT and 156 UNSAT |
| Matching scanners | 48 graphs, 1,115 lifted perfect matchings, 33,503 checked edge assignments |
| Maximum affine matching dimension by enumeration | 0, 1, 1, 2 on complete graphs of orders 2, 4, 6, 8 |

To replay the Lean modules, run the following in the pinned `formal-conjectures` Lake project with the four files copied into a writable directory and `RESEARCH` set to its absolute path.

```sh
lake env bash -c '
  set -eu
  export LEAN_PATH="$RESEARCH:$LEAN_PATH"
  modules="PNPScanProductCover PNPScanQuadraticTrace PNPScanPolarCosets PNPScanMatchingCarry"
  for m in $modules; do
    lean -t0 --root="$RESEARCH" -o "$RESEARCH/$m.olean" "$RESEARCH/$m.lean"
  done
  leanchecker -v $modules
'
```
