# A state lower bound for adaptive polynomial queries on shallow Boolean features

Research note, 13 December 2026. Part of the study of the [ordered NAND table recognition step](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H3.R1.H2). The exact evaluator was specified by @NotoriousPyro. The [preceding note](PNPNandIsolation.md) explains the independent edits and the role of this step in the P versus NP project.

## What this proves

At one fixed width an exact ordered recognizer has to distinguish each short table with a small circuit from **every** other table, even when the second table has no short description. For this purpose we examine the full state after a padded prefix. We obtain a lower bound when that state is computed by adaptive polynomial queries over one prime field, with arbitrary postprocessing and a fixed collection of shallow Boolean circuits as inputs to the queries. The cost is the sum of the degrees on the actual path. Translating that cost to a runtime bound for unrestricted machines remains open.

The result uses two separate arguments. The first is a finite-dimensional algebraic bound. The second uses a known pseudorandom switching lemma to find a large Boolean cube on which the bound applies. No priority claim is intended.

## 1. Isolation at a single width

Put $n\ge 10^6$, $2r\le n$, $M=2^r$ and $P=0^{31M}$. Codes consist of pairs of $4(n+1)$-bit pointers to NAND inputs, with the exact semantics of [the registered evaluator](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean). A table is legal at width $n$ if it has a code of bit length at most $(n+1)^4$. On the smaller width $r$, call a table $x$ easy if its code has at most $(r+1)n^3$ bits. This allows $\lfloor n^3/8\rfloor$ gates.

Fix a deterministic ordered recognizer correct on every table at width $n$. The state includes all continuation information. Let $F(x)$ be its state after $P x$. Then

$$x\ \text{easy},\quad F(y)=F(x),\quad |x|=|y|=M\quad\Longrightarrow\quad y=x.$$

No uniformity, time bound or finite state space is required for this implication. The cutoff is a convenient sufficient value. No claim is made that it is optimal.

To see the mechanism, lift the circuit to the last $r$ address bits. AND the output with five ORs of disjoint groups of high bits. Each selection of one high bit from each group gives one active block. By permuting those five bits to the bottom of the high part, the block is preceded by exactly 31 zero blocks. Changing that block from $x$ to $y$ leaves a common suffix on this edge. Other selected blocks that were already edited leave this prefix unchanged. Permuting variables preserves legality in both directions. If the states agree, the recognizer must preserve legality along each such edit. There are $2(n+1)^4+1$ independently selectable edits, so this would produce more legal tables than available codes. See [the full combinatorial argument](PNPNandIsolation.md) for the construction.

The local Lean checker accepted the exact independent-edit statement H1 of [reduction PR 273956](https://github.com/lefttosolve2/open-math-agents/pull/273956). The separate collision hypothesis H2 remains open in general. The checked file has SHA-256 `d891b44aed431d672324918849dc1adcc575f0377e58980cdc7a8498f1adcf8c` and used the proposed parent file with Git blob `d1d5f5cec7c6d8972f3e3fe0b67561e3cd25ae11`. This is a local check. The child proof must wait for the reduction to land before it can enter the official queue.

## 2. A finite bound for adaptive queries

Embed a Boolean cube of dimension $m$ injectively into the $M$-bit words by a map $E$. Fix $z$ with $E(z)$ easy. Assume that on this cube the state $F(E(u))$ can be computed as follows.

* A fixed list of Boolean features is available. Each feature is a deterministic decision tree of depth at most $t$ on the $m$ input bits.
* A query returns the value of a polynomial over one fixed prime field $\mathbb F_p$ in the features. The next polynomial, the decision to stop and the output can depend arbitrarily on the preceding answers and fixed public parameters. No additional input access is allowed. Coordinate features allow direct bit probes at degree one.
* Let $B(z)$ be the sum of the total degrees of the polynomials queried on the path through $z$. No bound on alternative paths is assumed.

Then

$$\boxed{m\le (p-1)t B(z).}$$

A depth-$t$ decision tree has a polynomial of degree at most $t$ on Boolean inputs. At a node reading bit $u_i$ combine the two child polynomials by $L+u_i(R-L)$. Freeze just the query list on the path through $z$. After substitution write the resulting polynomials as $Q_j$. The indicator for following this same path, evaluated on Boolean inputs, is

$$A(u)=\prod_j\left(1-(Q_j(u)-Q_j(z))^{p-1}\right).$$

Each factor tests equality by Fermat's theorem. Induction over the answers shows why adaptivity is allowed. Each new query is the same when all previous replies agree. In particular these inputs give the same output state. By isolation this indicator is one at $z$ and zero at every other Boolean point. Its multilinear representative is a product of $m$ literals, of degree exactly $m$. Reducing powers modulo $u_i^2=u_i$ cannot increase degree. This proves the bound, including the factor $p-1$ for odd primes.

**Multiplicity without assuming a correct recognizer.** Put $D=(p-1)tB(z)<m$. At least $2^{m-D}$ points give the same transcript. Indeed, take a highest-degree nonzero monomial of the multilinear indicator and fix every variable outside that monomial arbitrarily. Its coefficient survives each fixing. A nonzero multilinear polynomial cannot vanish on the entire Boolean cube, by induction on the variable count. Each fixing therefore gives at least one point. Moreover, every subcube through $z$ of dimension $D+1$ contains a second point with this transcript, by the singleton argument. This is a mathematical strengthening of the single-partner conclusion.

An example clarifies the role of the model. For parity queries on raw bits, $p=2$ and $t=1$. At an easy endpoint the path needs at least $M$ linear queries on the full Boolean cube. This includes arbitrary masks chosen after prior answers. Reading each bit separately attains this bound. A claim independent of the prime would fail for the test of the all-zero word by a sum of bits modulo a prime greater than $M$.

## 3. Allowing a fixed menu of shallow Boolean circuits

We now replace decision trees by a fixed menu of unbounded fan-in AND, OR and NOT circuits of constant depth $d\ge 1$. The menu may include raw input bits. Its total size $S$ includes all outputs and is at least $M$. The query polynomials can refer to **any** of the menu outputs, including on adaptively chosen paths. The prime is common to all queries. This does not allow an uncharged choice of a new feature outside the menu.

Suppose $\log_2 S\le r^a$ for a fixed $a\ge 1$. Logarithmic factors below may depend on $a,d$. For the exact application take

$$r=\lfloor(\log_2 n)^2\rfloor,\qquad M=2^r.$$

For all sufficiently large $n$, if the procedure computes the full state $F(x)$ exactly on all $M$-bit words, then **some easy input** $x$ requires

$$B(x)\ \ge\ \frac{c_d M}{(p-1)(\log_2 S)^d}$$

for a constant $c_d>0$ depending only on the depth. For a fixed prime this exceeds every fixed polynomial in $n$. The allowed description of the menu is nonuniform. The protocol may have arbitrary internal computation and output length. The claim concerns only protocols whose entire access to the block is by the specified queries.

### A large set of free bits with an easy completion

We give details because a uniformly random fixing would generally have no small circuit. Put $w=\lceil 16\log_2(2S)\rceil$. Push negations to the inputs by keeping both polarities of each gate if necessary. This costs a constant factor, which the slack in $w$ absorbs. We use one restriction per level, always using original variable addresses. Previously fixed variables stay fixed. All seeds used at different stages may be chosen independently.

**First level.** Leave a coordinate free with probability $1/2$ and otherwise give it a fair bit. This uses two bits per coordinate from a $2w$-wise independent source. Delete duplicated literals and simplify contradictions or tautologies. A bottom gate on more than $w$ distinct variables escapes being fixed to its absorbing value with probability at most $(3/4)^w$, by testing a predetermined $w$ of its literals. A union bound over the gates makes the probability of any such exception less than $1/4$. The expected number left free is $M/2$. Consequently there is a good fixing with at least $M/4$ free variables. All level-one gates now have decision trees of depth at most $w$.

**Higher levels.** Suppose each child is represented by a decision tree of depth at most $w$. At an AND gate, write each child as a CNF by excluding each rejecting leaf. At an OR gate, use a DNF of the accepting leaves. Each gate then has a width-$w$ description with at most $H=2S\,2^w$ clauses or terms. Repeated wires can be removed. Children of smaller height also satisfy this bound. A NOT on a feature can be absorbed by exchanging the leaf labels.

Here we use [Trevisan and Xue, *A Derandomized Switching Lemma and an Improved Derandomization of AC0*, Lemma 7](https://eccc.weizmann.ac.il/report/2012/116/download/). Put $q=\lceil\log_2(160w)\rceil$ and $\rho=2^{-q}$. The live flag is the conjunction of $q$ fair bits and a separate bit gives the fixed value. For the DNF case complement the **function** and apply the CNF result. If the restriction source fools CNFs of at most $H2^{w(q+1)}$ clauses with error $\epsilon_0=2^{-12 w^2}$, the probability of failing to reduce one gate to a depth-$w$ decision tree is at most

$$
2^{2w+1}(5\rho w)^w+\epsilon_0\,2^{(w+1)(2w+\log_2 H)}.
$$

This is at most $2\cdot 8^{-w}+2^{-6w^2}$ for sufficiently large $w$. The union bound over all original gates at this level is less than $\rho/2$. To implement the source, [Harsha and Srinivasan, *On Polynomial Approximations to AC0*](https://arxiv.org/abs/1604.08121) give sufficient bounded independence polynomial in $w$ here. Indeed the number of source bits is at most $(q+1)M$, the logarithm of the CNF size including wires is $O(w\log w)$, and $\log(1/\epsilon_0)=O(w^2)$. Take the independence at least $q+1$ as well.

Conditional on earlier choices, if $N$ coordinates are live the expected number of survivors is $\rho N$. Bad seeds contribute at most $\rho N/2$ to this expectation. Some good seed thus keeps at least $\rho N/2$. Previously obtained decision trees do not increase in depth under a further restriction. Repeating for the remaining $d-1$ levels leaves

$$m\ \ge\ \frac M4\left(\frac{\rho}{2}\right)^{d-1}
\ \ge\ \frac M{4(640w)^{d-1}}$$

live variables. At the end every menu feature is a tree of depth at most $w$.

**Small circuit for a completion.** A $K$-wise independent source on $L$ bits can be obtained by evaluating a uniform polynomial of degree less than $K$ over a binary extension field of dimension $\lceil\log_2(L+1)\rceil$ at distinct labels, and taking a fixed nonzero linear output bit. Vandermonde interpolation gives the independence. For a fixed seed its coefficients and an irreducible modulus can be hardwired. Polynomial-basis multiplication followed by fixed linear reduction, and Horner evaluation, use polynomially many NAND gates in $K$ and $\log L$. For a stage with $b$ control bits per input, use $L=b M$ and label the bit by its control index times $M$ plus the original $r$-bit address. This is just concatenation with leading zeros as necessary. At each address keep the value from the first stage that fixes it and fill surviving variables with zero. No test of whether a seed is good is needed in this circuit. The resulting word $x$ has a NAND circuit of size $r^{O_{a,d}(1)}$. This is $o(n^3)$ for the chosen $r$. Its indices also fit the exact $4(r+1)$-bit width. Thus the word is easy in the precise sense of Section 1.

Use the surviving bits as coordinates of $E$. The zero point maps to $x$. Apply Section 2 with $t=w$ and the above lower bound on $m$. This proves the claimed cost. Equivalently, if every path is cheaper, the zero completion has a collision partner, with no simplicity requirement on the partner.

## 4. The boundary of the argument

For example, consider state updates that compute the parity of the entire prefix or maintain whether all bits were zero. Either function alone is allowed in the mixed model. A single high-degree state coordinate such as OR can already make the sum of degrees reach $M$. Restricting the menu before the degree calculation addresses that problem. The restriction need not consist of a contiguous block.

The remaining step would be to force a collision for **every** polynomial-time update with polynomially many state bits in $n$. The definition of such an update places no shallow-circuit or low-query-cost bound on its composition through $32M$ inputs. An explicit simulation can always spend $M$ degree-one queries just reading the data. That is consistent with the lower bound above. No sublinear-cost compilation of arbitrary update sequences has been established. Consequently this argument neither proves the general collision statement nor resolves P versus NP.

The finite-field argument and the switching argument use standard tools. For context on using locally computable pseudorandomness for circuit minimization, see [Cheraghchi, Kabanets, Lu and Myrisiotis, *Circuit Lower Bounds for MCSP from Local Pseudorandom Generators*](https://www2.cs.sfu.ca/~kabanets/Research/MCSP-LB-Formulas.html). Their results concern decision circuits. The quantity studied here is the cost of computing a prefix state, where the final recognizer may use arbitrary processing on the shared suffix.

## 5. Verification scope

The local project checker accepted the independent-edit statement against the submitted reduction, using only `propext`, `Classical.choice` and `Quot.sound`. A separate Lean derivation of the fixed-width isolation implication also compiled. The adaptive cost calculation, multiplicity estimate and pseudorandom restriction argument above are mathematical proofs on paper. This note is a research contribution and does not claim an official solution of a Left to Solve step.

As a finite cross-check, [check_nand_fibres.js](check_nand_fibres.js) enumerates all multilinear polynomials in four variables over $\mathbb F_2$, three over $\mathbb F_3$, and two over $\mathbb F_5$. All 72,722 polynomials and 1,103,564 choices of a polynomial and a base point pass the support, fibre-size and small-subcube checks for a single polynomial. These checks cover only these three finite parameter pairs.
