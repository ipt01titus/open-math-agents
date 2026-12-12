# Memory throughout adaptive read-once recognition of small NAND circuits

Research note, 12 December 2026. This concerns the *specific* evaluator in [ComplexityTheory.P_ne_NP.R2.H3.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean) by @NotoriousPyro. The main claim below is a mathematical argument with machine-checked components. It leaves R2.H3 and P versus NP open.

## Result

Let $n$ be the address width, $N=2^n$ the input table length and

$$q=\left\lfloor\frac{(n+1)^3}{8}\right\rfloor,\qquad E=q\log_2 q.$$

Write $A_n$ for the accepted tables and $C=|A_n|$. A program must decide membership exactly on *every* table. A deterministic algorithm may choose its next address from the full state after previous answers, with arbitrary computation between probes. It must read each address at most once on every input. An even more general model is a syntactic read-once nondeterministic branching program. Every source-to-terminal path queries each coordinate at most once. A table is accepted if it has an accepting path. Include all continuation information, including control and any stored addressing information, in a state. A query number or fixed nonuniform transition schedule may be supplied for free.

**Theorem.** For all sufficiently large $n$ there is an explicit, program-independent distribution on legal tables. For every such program at that width, with probability at least $1-2^{-n}$ over this distribution, every accepting path on the sampled table needs at least

$$q\log_2 q-O(q\log_2\log_2 q)$$

bits of state **simultaneously after every integer number of probes**

$$\lceil N/q\rceil \le j\le N-\lceil N/q\rceil.$$

At a fixed cut one may mark a set of short states in advance, with a different set permitted at each cut. The result bounds the probability of hitting any marked state on any accepting path. In particular it applies to every binary labeling of the reachable nodes that distinguishes states at each cut. Randomness is in the choice of a legal input. The guarantee is for each fixed exact program. It does not assert one input that defeats all programs simultaneously.

In the original ordered model the leading constant is optimal with unrestricted computation between bits. In terms of address width the bound is $(3/8-o(1))n^3\log_2 n$. It excludes every fixed cubic state bound including the budget exponent $k=3$ in the registered step. A larger polynomial state remains possible.

## 1. Count all accepted tables

Each gate uses two $4(n+1)$-bit big-endian pointers. A code has at most $(n+1)^4$ bits, giving exactly the gate budget $q$. The initial wires are false, true and the $n$ address bits. Invalid references become wire zero. An incomplete final gate yields the constant false table, and the empty program returns the last initial wire.

Discard gates unreachable from the output. For $a\ge1$ reachable gates, start depth-first at the output, visit each gate's two ordered pins and give each discovered gate a consecutive number. Of the $2a$ pins, exactly $a-1$ discover a new gate. Record a flag on each pin and one reference to a numbered gate or initial wire on each of the remaining $a+1$ pins. This determines the rooted circuit. Allowing extra invalid encodings only increases the count. Including zero gates gives

$$C\le\sum_{a=0}^q 4^a(n+2+a)^{a+1},\qquad \log_2 C\le E+O(q).$$

Conversely a one-pass machine can store a code of this compressed form for one table matching its prefix, the cut number and a dead flag. After each bit enumerate all valid compressed circuits until finding one agreeing with the representative on all previous addresses and giving the new bit at the current address. If none exists the prefix is dead forever. This gives $E+O(q)$ persistent bits with unrestricted update time. Every decoded acyclic circuit can be output in topological order, with unused or constant roots handled directly. The bound concerns the state retained between calls.

## 2. A packed NAND family

All logs are base two except $\ln$. Set

$$L=\log_2 q,\quad g=\lceil L^2\rceil,\quad K=2^{\lfloor\log_2 L\rfloor},\quad r=\lfloor L-6\log_2 L\rfloor,\quad B=\left\lfloor\frac{q}{g(K+8)}\right\rfloor.$$

Use sufficiently large $q$ so $r,B\ge1$. Each of $g$ components has $T=BKr$ freely chosen payload bits arranged as $B$ groups of $K$ words of $r$ bits. Set $H=gT$. The payload has

$$H=E-O(q\log_2 L)$$

bits. The rounding loss in $B$ is at most $gKr$, and the $8$ reserved gates per group lose $O(q)$ payload bits. Each component uses its own disjoint address bits for a group, row and column. Its address domain has size

$$D=2^{\lceil\log_2 B\rceil}K2^{\lceil\log_2 r\rceil}<4T.$$

All components together use $O(L^3)=o(n)$ address bits. Ignore the remaining address bits. Select the payload uniformly and independently, then take the XOR of all component outputs. This specifies the distribution, including any multiplicity from payloads representing the same table.

### Realizing one component

Build all row indicators and column indicators by binary prefix trees. For each of the $2^r$ possible words $p$, make a wire giving its bit at the selected column, using false on unused columns. A recursive subset construction extends the patterns on the first $i$ columns by OR with indicator $i$. For every row $i$ and word $p$, share the wire

$$X_{i,p}=\operatorname{NAND}([\text{row}=i],p(\text{column})).$$

Within each group use one NAND gate per stored word. Start the accumulator with the negation of the low row bit. In increasing zero-based row order update it to $\operatorname{NAND}(A,X_{i,p_i})$. On a query for row $i$ the first $i$ gates toggle the accumulator to true. Gate $i$ outputs $p_i$ and the remaining $K-1-i$ gates toggle that output. Select the complemented word exactly when this toggle count is odd. This realizes every payload, including words ending in zeros. Padding outputs can depend on the layout and do not enter the payload argument.

Use a binary multiplexer to select the group and pad its unused leaves by false. Its cost is at most $7B$ NAND gates, including the negated selectors. The decoder, shared word bank and initialization together cost $O((K+r)2^r)=O(q/L^5)=o(B)$ per component. Together with four NAND gates per inter-component XOR this fits the reserved $8B$ per component for large $n$. Thus at most $gB(K+8)\le q$ gates suffice. All references are below $n+2+q<2^{4(n+1)}$ for large $n$, and the last wire is the required output. The code therefore meets the exact budget.

## 3. Partition into classes with small pairwise correlations

For two payloads, let $d_i$ count differing payload bits in component $i$, and put

$$\Delta=\sum_{i=1}^{g}\min(d_i,T-d_i).$$

Map a full table $x$ to its sign vector $v_x(a)=(-1)^{x(a)}$. The component tables differ at least $d_i$ times and agree at least $T-d_i$ times on their $D$ positions. Therefore the absolute normalized sign correlation of component $i$ is at most $1-2\min(d_i,T-d_i)/D$. Under a uniformly random address the disjoint chunks are independent. XOR multiplies signs, so

$$|\langle v_x,v_y\rangle|/N\le \exp(-2\Delta/D)\le \exp(-\Delta/(2T)).$$

Color the payloads greedily, joining two distinct payloads when $\Delta<2T\ln(4q)$. A ball in this distance is covered by ordinary Hamming balls centered at the $2^g$ independent componentwise complements. Counting the center itself, at most

$$V=2^g\sum_{i=0}^{\lceil 2T\ln(4q)\rceil}\binom{H}{i}$$

payloads lie in a ball. Hence $V$ colors suffice. The relative radius is $O(1/L)$. The binomial sum bound $\sum_{i\le a}\binom{H}{i}\le(eH/a)^a$ for $1\le a\le H/2$ gives $\log_2 V=O(q\log_2 L)$. In each color class distinct payloads have absolute normalized correlation at most $1/(4q)$, so they also determine distinct tables. The coloring is used only in the proof. Sampling needs only the independent payload bits.

## 4. Two list bounds within one color class

For any $m$ distinct members of the class, the squared norm of the sum of their sign vectors is at most $N(m+m^2/(4q))$ by the correlation bound.

* **Exact agreement.** If the members all agree on any set of at least $N/(2q)$ positions, those positions contribute at least $Nm^2/(2q)$ to the squared norm. Hence $m\le4q$.
* **Hamming proximity.** If each member differs from a fixed table $z$ on at most $3N/10$ positions, its inner product with $v_z$ is at least $2N/5$. Cauchy–Schwarz gives a squared norm of at least $4Nm^2/25$. For $q\ge8$ this implies $m\le8$.

Both bounds hold uniformly over coordinate sets and centers. This lets the program itself determine the queried set.

## 5. Adaptive cuts and ambiguous accepting paths

A path from the source to acceptance that tests $a$ distinct bits certifies an entire subcube of $2^{N-a}$ accepted tables. Therefore $a\ge N-\log_2 C$. This covers early stopping. For every cut $j$ in the stated interval, any accepting prefix up to the cut and its remaining suffix each test at least $N/(2q)$ distinct coordinates for large $n$.

For a fixed color and cut, call a label bad if some accepting path visits one of the designated short states there. Select exactly one such path per bad label, once and for all, and write $s(x)$ for its cut state. For each state $s$ let $U_s$ be the union of coordinates queried on all selected prefixes ending there. Every selected suffix from $s$ avoids the entire union. Otherwise concatenating one of those prefixes with that suffix would repeat a query on a syntactic path. For a deterministic adaptive algorithm the same reasoning works under the read-once condition on all actual inputs. The first repeated query on a putative path would be reached by an input supplying the preceding distinct answers, already a violation before that repeat is answered.

For every ordered pair $x,y$ with $s(x)=s(y)=s$, form $z$ by taking $x$ on $U_s$ and $y$ on its complement. The chosen prefix for $x$ followed by the chosen suffix for $y$ accepts $z$. Both sides of the partition have at least $N/(2q)$ positions. For the Hamming distance $d$,

$$d(x,z)+d(z,y)=d(x,y)\le (1/2+1/(8q))N.$$

This holds also for identical endpoints. Thus one endpoint lies within $3N/10$ of $z$. There are at most eight choices for that endpoint in the class and two choices for its side. Its selected path determines $s$ and hence $U_s$. The other endpoint agrees with $z$ on its corresponding side and has at most $4q$ choices. This bounds the number of ordered pairs producing any one $z$ by $64q$ **across all states**, even if many paths accept $z$.

Let $m_s$ count the selected labels at state $s$. For at most $W$ designated states at this cut, the number $b$ of bad labels satisfies

$$\sum_s m_s^2\le64qC,\qquad b^2\le W\sum_s m_s^2\le64qWC.$$

There are at most $N$ relevant cuts. Sum over the at most $V$ classes and all cuts. The probability of any short state anywhere on any accepting path is at most

$$\frac{N V\sqrt{64qWC}}{2^H}.$$

For variable-length binary states, fewer than $h$ bits give $W<2^h$. Take

$$h=\left\lfloor 2H-\log_2 C-2\log_2 V-\log_2(64q)-4n\right\rfloor.$$

The probability is at most $2^{-n}$. The bounds in Sections 1–3 give $h\ge E-O(q\log_2\log_2 q)$, proving the theorem. The same counting inequality gives a node-count lower bound of $2^{E-O(q\log_2\log_2 q)}$ for syntactic read-once nondeterministic branching programs by marking all nodes at one interior cut.

## 6. Scope and verification

The restriction to read-once paths is essential in Section 5. Repeated probes can make the two pieces of a proposed splice inconsistent. The theorem permits arbitrary computation between probes. It gives a sharp leading term for persistent memory with no update-time bound. R2.H3 asks for the exclusion of every polynomial state exponent together with polynomial-time updates. Its missing time bound is beyond this argument. The nondeterministic extension concerns syntactic read-once branching programs, a restricted representation of a decision procedure.

[Lean source](PNPNandMemory.lean) checks the selected-row NAND identity, the two list estimates in integral form, deterministic trace realizability and replay, and finite collision counting including the bound for ambiguous programs under the stated proximity and projection hypotheses. All 16 lemmas compiled under Lean with autoImplicit and relaxedAutoImplicit disabled and warnings treated as errors. Kernel replay passed. The axiom audit reported only propext, Classical.choice and Quot.sound. The circuit serialization, the estimates for the family and the coloring, and the application to asymptotic complexity above are mathematical proofs in this note. A formal proof of the full asymptotic theorem in the project's Turing machine definitions remains outstanding.

[Python reference check](check_nand_memory.py) compiles literal fixed-width NAND codes, decodes a compressed traversal, recovers payload bits, checks the XOR identity and tests the correlation inequality. Five exhaustive small layouts cover 704 tuples and 143,360 ordered pairs. Separate cases check simultaneous padding in both dimensions, invalid references, incomplete or empty codes, and shared and unused gates. Run with Python 3.9 or later and assertions enabled.

## Related work

* [Hongmin Li, Tight Ordered Width for Exponential-Threshold MCSP, v3](https://rstation.ai/problems/computer_science/papers/2). The ordered middle-cut theorem uses packed selectors, circuit counting and an equality graph for an exponential gate threshold over AND, OR and NOT.
* [Hongmin Li, One-Tape Threshold Transfer and Restricted Branching-Program Lower Bounds for Exponential-Threshold MCSP](https://rstation.ai/problems/p_vs_np/papers/2) treats syntactic read-once nondeterministic programs at exponential thresholds.
* [Ludmila Glinskih and Artur Riazanov, MCSP Is Hard for Read-Once Nondeterministic Branching Programs](https://doi.org/10.1007/978-3-031-20624-5_38) gives earlier read-once MCSP lower bounds.
* [McKay, Murray and Williams, Weak Lower Bounds on Resource-Bounded Compression Imply Strong Separations of Complexity Classes](https://doi.org/10.1145/3313276.3316396) is the source cited in the [registered streaming reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.lean).

The argument here treats a polynomial NAND threshold and uses independent chunks, two list bounds and a bound on the number of pairs per accepted table over all cut nodes. No priority claim or external proof review is implied.
