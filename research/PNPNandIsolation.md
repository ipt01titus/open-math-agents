# When one collision would force too many small NAND tables

Research note, 12 December 2026 · [Registered problem](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H3.R1.H2) · [Evaluator and statement](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean) by @NotoriousPyro.

**Status.** The implication from two hypotheses to the exact registered step has passed the project's local Lean checker. Section 2 proves the first hypothesis on paper. Section 3 describes the open computational hypothesis. Section 4 gives a separate lower bound for adaptive reading under a restriction on repeated addresses. P versus NP remains open.

## 1. The ordered scanner must isolate every easy endpoint

An $n$-input Boolean table is written in binary address order. Let $A_n$ be the language computed by codes of length at most $b=(n+1)^4$ in the registered NAND evaluator. There are $q=\lfloor(n+1)^3/8\rfloor$ gates available, each using two $4(n+1)$-bit pointers. Initial wires are false, true and the input variables in order. An invalid reference returns false. An incomplete code outputs false. An empty code returns the last initial wire.

Fix $2r\le n$, let $M=2^r$ and write $p=0^{31M}$. For any deterministic ordered recognizer for $A_n$, let $F_{n,r}(x)$ be its full state after the first $32M$ bits $p\,x$. Here $x$ is an arbitrary $M$-bit word. We include all control information necessary to continue the run. There is no assumption on update cost in the following lemma.

**Isolation lemma.** For all sufficiently large $n$, if $x$ is an $r$-input truth table with some code of at most $(r+1)n^3$ bits, then

$$\forall y\in\{0,1\}^{M},\quad F_{n,r}(x)=F_{n,r}(y)\ \Longrightarrow\ x=y.$$

The other table $y$ can have arbitrary circuit complexity. Equivalently, the inverse image of the reached state contains only $x$. Two small tables never merging is a weaker condition, since a large table could otherwise merge with a small one.

## 2. Five groups of control variables

The length budget on $x$ gives at most $\lfloor n^3/8\rfloor$ NAND gates. Lift its computation to the last $r$ inputs of an $n$-input table. Re-encode every pointer at the new width, translate initial and gate indices, and map each originally invalid reference to the false wire. Incomplete programs give the constant false. For $r=0$ simply use the appropriate constant wire. At positive arity an empty program selects the last data input. For large $n$ all translated references fit.

Split $5s$ of the other inputs into five disjoint groups of size $s=\lfloor(n-r)/5\rfloor$. Ignore the unused variables. Start with the function

$$g(c,u)=x(u)\ \land\ \bigwedge_{a=1}^5\bigvee_{j=1}^s c_{a,j}.$$

An OR needs at most three NANDs and an AND at most two. The added cost is at most $15(s-1)+10$, well within $q-\lfloor n^3/8\rfloor=\Omega(n^2)$. Thus the base table is in $A_n$.

Select one control in each group. Fix all other controls, including unused variables, to zero. This defines a set of $32M$ positions, called a slab here. Its **active block** consists of the $M$ positions with all five selected controls equal to one. For two different choices, one of the selected controls must be zero on the other slab. Each active block therefore misses every other slab, including its inactive part.

There are $s^5\ge\lfloor n/10\rfloor^5$ choices. This exceeds $D=2b+1$ for all sufficiently large $n$. Select $D$ of them. For each subset $U$ of these choices, let $G_U$ be the base table with $x$ replaced by $y$ on the active blocks indexed by $U$. If $x\ne y$, all $2^D$ tables differ as functions. We do not initially claim that they all have small circuits.

Consider any $i\notin U$. Permute input variables so that the five controls of $i$ sit immediately above the $r$ low data bits. Then $G_U$ begins with $p\,x$ and $G_{U\cup\{i\}}$ begins with $p\,y$. They have exactly the same remaining tail. Membership in $A_n$ is invariant under the permutation and its inverse. For a nonempty well-formed code, rename the input references and leave internal wires unchanged. A permuted empty-code function can be reissued by two NAND negations of the appropriate variable. A malformed code still gives false. These details cover the exact evaluator.

If the two padded prefixes merge, every common tail gives the same answer. Thus the endpoints of every edge of this subset family have identical membership. The empty subset is accepted, so induction gives acceptance of every subset. But padding a code of length at most $b$ with a distinct end symbol gives at most $3^b$ encodings. Each code determines just one table, whereas

$$2^{2b+1}>3^b.$$

This proves isolation. The use of a ternary count matches the Lean proof and avoids any conventions about leading zeros.

### Relation to the Lean hypotheses

The [reduction source](NandIsolationReduction.lean) is a copy of the proposed file `reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2.lean`. Its first hypothesis asks for this independent family, with different outputs witnessed at an address and with a common tail for each edge. The second asks for one collision with one short-code endpoint at arbitrarily large widths. Neither hypothesis mentions the other. The Lean proof transports the state equality through the tail, uses the edge equivalences, inducts on finite subsets and proves the finite counting contradiction. It does not assume that the family members are initially accepted. It does not prove either hypothesis separately.

## 3. What the open collision statement entails

Suppose initialization and updates are fixed polynomial-time functions in the project's model. On every prefix of length at most $2^n$, assume that the state has length at most $(n+1)^k+k$ for some fixed $k$. The remaining conjecture asks for arbitrarily large $n$ with some $2r\le n$ and distinct $x,y$ having equal states after the padded prefixes, with $x$ computable by an $r$-input code of length at most $(r+1)n^3$. **No readout or correctness assumption is made in this conjecture.** It is a sufficient condition for the registered lower bound. We have no converse.

For $k\le3$ the collision follows from the [packed lookup construction](PNPNandMemory.md), §2. Choose $r=\lfloor n/2\rfloor$ and let $q_0=\lfloor n^3/8\rfloor$. A single lookup with $K=\Theta(\log q_0)$ rows, word length $\lfloor\log_2 q_0-6\log_2\log_2 q_0\rfloor$ and $\lfloor q_0/(K+8)\rfloor$ groups stores $(1-o(1))q_0\log_2 q_0$ independently visible bits. Only $O(\log n)$ address bits are used. The remaining bits can be ignored. Each code fits the required $(r+1)n^3$ bits. The number of words exceeds the number of binary states of length at most $(n+1)^3+3$ for large $n$. This gives even two easy endpoints. **The unresolved case is unbounded fixed exponents $k\ge4$.**

For large $k$, counting all input words only gives an arbitrary collision. With unlimited computation one can retain a matching circuit, a length counter and a dead flag. After each bit enumerate all candidates, using the representative to compare the entire old prefix. Any other input sharing a final state with a matched word must be the same word. For the padded problem the same enumeration can run over all possible $r$ in parallel with polynomially many persistent bits. This illustrates why an efficient-update argument is indispensable.

**A consequence of a scanner.** Fix any $\epsilon>0$. If an ordered polynomial-state, polynomial-update recognizer exists, choose a sufficiently small fixed positive rational $a$ and set $n=2^{\lfloor ar\rfloor}$ for $M=2^r$. The condition $2r\le n$ eventually holds. The $32M$ updates require $M\operatorname{poly}(n)$ time and polynomial space in $n$ in the separate-call implementation. Choosing $a$ after fixing the exponents yields a uniform map on $M$-bit tables computed in $O(M^{1+\epsilon})$ time and $O(M^\epsilon)$ space. For $0<\epsilon<1$ its output, with a length field, is shorter than its input for large $M$. By isolation, **both endpoints of every collision** require more than $\lfloor n^3/8\rfloor$ NAND gates, hence more than $M^\delta$ gates for some $\delta>0$. A nondeterministic verifier guesses the other stream, computes the two states in parallel and checks inequality of the input streams and equality of states. All but at most $2^{O(M^\epsilon)}$ tables have a partner, since each exceptional singleton uses a separate state. This does not give a deterministic way to find a collision.

One restricted case has a direct algebraic proof. If the state is encoded injectively by Boolean coordinates $f_i$ of multilinear degrees $d_i$ over $\mathbb F_2$, a singleton fibre for the all-zero word gives

$$\prod_i(1+f_i(x)+f_i(0))=\prod_{j=1}^{M}(1+x_j)$$

as Boolean functions. The unique multilinear representative on the right has degree $M$. Multilinearization cannot increase degree, so $\sum_i d_i\ge M$. Taking $r=\lfloor n/2\rfloor$ rules out polynomially many coordinates of polynomial degree in $n$. Even a very small nonlinear update can yield high degree after many calls, so this degree argument does not settle the general case.

## 4. A separate adaptive lower bound

Now allow a deterministic exact algorithm to choose the next address from the answers so far. The state must include all continuation information. We make **no restriction on infeasible paths** through this algorithm. Put $N=2^n$, $E=q\log_2 q$. Consider the cut immediately after the $j$-th distinct address has first been read. The cut is defined by the preceding history. For a layered implementation that uses clock information, include the clock needed to continue, since different inputs can reach the same distinct count at different times.

**Claim.** Suppose that on every actual input, for each cut in question, the later computation reads at most one distinct address already seen by that cut. The later computation may read this address many times. For all sufficiently large $n$ there is a program-independent distribution of legal inputs on which, for each fixed such program, with probability at least $1-2^{-n}$ the state has length at least

$$E-O(q\log_2\log_2 q)$$

simultaneously for all $j$ from $\lceil N/q\rceil$ to $N-\lceil N/q\rceil$ satisfying the program-wide assumption. In particular this covers programs repeating at most one query on every actual run, and programs that revisit many different addresses at disjoint times with at most one still to be revisited across each cut. A bound on the total number of probes by $N+1$ alone does not impose this condition.

### Rerouting the continuation

Use the [previous read-once distribution and coloring](PNPNandMemory.md), reserving $3n+2$ gates by reducing the construction budget first. This costs $O(n\log n)$ payload bits. Each one-bit change to each resulting table is legal. Test for the chosen address using at most $n$ negations and $2(n-1)$ NANDs for conjunctions, then XOR the indicator with the old output in four NANDs. The initial reference to $q$ in the coloring estimates can be retained as the correlation parameter, independently of the reduced construction budget.

Every actual accepting run must query at least $N-\log_2 C$ distinct positions, where $C=|A_n|$. Otherwise varying the unqueried bits gives too many accepted tables. The [earlier rooted circuit count](PNPNandMemory.md) gives $\log_2 C\le E+O(q)$, so all these cuts are reached.

At a cut, record the state and a tag giving the address and bit of the one crossing, or a marker if there is none. For two inputs $x,y$ with the same record, write $P,Q$ for their respective prefix supports. Form $z$ equal to $x$ on $P$ and $y$ elsewhere. Its actual prefix is that of $x$. From the common state consider the continuation on $z$, with queried set $S(z)$. Set

$$B=S(z)\cap P,\qquad D=\{i\in B\setminus Q:x_i\ne y_i\}.$$

Change $y$ to $w$ by writing $x$ on $D$. This preserves the prefix of $y$ and changes at most one bit. So $w$ is legal and its continuation accepts. Suppose the two continuations on $z,w$ disagree in value at an address queried by both. Such an address must lie in $B\cap Q$ by construction. Since $|B|\le1$, this forces $D=\varnothing$ and $w=y$. The common address is therefore a crossing on $y$, and the equal tags give the same bit on $x$. This contradicts disagreement.

For deterministic adaptive continuations, agreement on jointly queried addresses suffices for identical execution. A first divergence would follow a common query with different answers. Thus $z$ is accepted. [PNPNandReroute.lean](PNPNandReroute.lean) checks this argument, including the trace lemma.

### Counting the source pairs

For an accepted splice $z$, running the program to the cut recovers $P$ itself. This is the advantage of determinism. The first source agrees with $z$ on $P$ and the second on the complement. Both sets have size at least $N/q$. In each color class the earlier projection bound allows at most $4q$ choices for each source. Hence at most $16q^2$ ordered pairs per $z$ over **all** records in the class.

Let $H=E-O(q\log_2\log_2 q)$ be the payload length and let $V$ be the number of colors with $\log_2 V=O(q\log_2\log_2 q)$, as established in the previous note. There are fewer than $2^h$ binary states shorter than $h$ bits and at most $2N+1$ tags. By Cauchy–Schwarz and the preceding pair bound, the fraction of all payloads encountering a short state at any specified collection of at most $N$ such cuts is at most

$$N V\, 2^{-H}\sqrt{2^h(2N+1)\,16q^2 C}.$$

Take $h=\lfloor 2H-\log_2 C-2\log_2 V-\log_2((2N+1)16q^2)-4n\rfloor$. This proves the claim. The earlier finite counting lemma is [NandMemory.boundedMix](PNPNandMemory.lean).

### More than one crossing

For a budget of $a\ge1$ distinct crossing addresses, reserve $a(3n+2)$ gates. A sufficient tag for $y$ records the union of addresses in $Q$ exposed by any continuation on a word obtained by fewer than $a$ edits outside $Q$, with their original bits. If $|B|\le a$, any common disagreement at an address in $B\cap Q$ implies $|D|<a$, so the altered continuation on $w$ is covered by this tag. The same proof applies. If every such union has size at most $v$, the tag fits in $O(v(n+1)+1)$ bits by sorting and padding. Thus the leading $(1-o(1))E$ bound persists for $an=o(q)$ and $vn=o(E)$. These are extra conditions. Large unions are possible even when every individual continuation has few crossings.

**Counterexample to using just the original tags at two crossings.** On eight bits $a,b,e,c,f,d_1,d_2,d_3$, read $b$. If $b=1$ read $e,a$ and accept early when $e=0$. Otherwise, for $b=0$, read $c,f$. On live paths forget the prefix and enter a common state. Accept if any $d_i$ is one, otherwise accept if $a=0$, otherwise accept if $b=0$. Every actual run repeats at most two addresses. The all-ones and all-zeros words reach the common state with empty original crossing tags. Their whole radius-two balls are accepted. Yet the splice with ones exactly at $a,b,e$ rejects. Flipping the fresh $a$ on the all-zeros continuation exposes a new read of $b$. This refutes the proposed generic splicing rule only. It gives no upper bound for NAND recognition.

## 5. Checks and context

* [check_nand_isolation.py](check_nand_isolation.py) checks 832 permuted codes, 12,480 inverse edits and one family of 65,536 different subset edits. It also checks all 240 distinct ordered pairs in an auxiliary permutation-invariant model. The small experiments test the geometry, independently of the asymptotic inequality $s^5>D$.
* [check_nand_adaptive.py](check_nand_adaptive.py) checks 771,584 small cases across two crossing budgets. Of these, 590,208 satisfy the hypotheses and 108,608 require an edit. It verifies all 256 inputs of the counterexample and 2,081 literal NAND patch programs. Use Python 3.9 or later with assertions enabled.
* Lean 4.33.1 with the project's pinned formal-conjectures checkout was used. The auxiliary adaptive module imports [PNPNandMemory.lean](PNPNandMemory.lean) and passed strict compilation and kernel replay. The project checker accepted the reduction locally with only the standard axioms. The asymptotic proofs in this note are written mathematics.
* [McKay, Murray and Williams, Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf) gives background on the streaming approach. [Korten, The Hardest Explicit Construction](https://arxiv.org/abs/2106.00875) gives background on constructing hard truth tables. The conditional two-stream verifier here does not implement a deterministic construction. The [previous fixed-schedule argument](PNPNandRepeated.md) and Section 4 impose different restrictions.

No claim of priority or independent peer review is made.

