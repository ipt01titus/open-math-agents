# Repeated probes and actual update time for the registered NAND evaluator

Research note, 12 December 2026. Target [R2.H3](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H3), using the specific evaluator in [R2.H3.R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.H3.R1.lean) by @NotoriousPyro. This is a partial result. The full conjecture and the registered hypothesis remain open.

## What the bounds say

Take the $N=2^n$ bits of a Boolean truth table in binary address order. Write

$$q=\lfloor(n+1)^3/8\rfloor,\quad L=\log_2 q,\quad E=qL.$$

The task is to decide exactly whether some legal NAND code with at most $(n+1)^4$ bits computes the table. All logarithms below are binary.

**Theorem 1 (repeated probes).** Fix $0<\epsilon<1/3$. An exact layered branching program uses a fixed list of $R\le kN$ addresses, where $1\le k\le(1/3-\epsilon)n$ is an integer. Addresses may repeat arbitrarily. The program can be nondeterministic, with acceptance by existence of an accepting path. Let $s_j$ be the log of the number of possible states after probe $j$, including control and any information available to subsequent blocks. For sufficiently large $n$,

$$\boxed{\ \sum_{j=1}^{R-1}s_j=\Omega_\epsilon(NE),\qquad \max_j s_j=\Omega_\epsilon(E/k).\ }$$

An absorbing answer can implement early termination. Computation between probes and knowledge of the layer index are free. The first bound sums the logs of the layer widths. Maxima at different layers may occur on different inputs. In particular, if peak memory is $O(n^3)$ bits, any such schedule needs $\Omega(2^n\log n)$ probes. With $O(n^2)$ bits it needs $\Omega(n2^n)$ probes. These consequences follow by taking $k=\max(1,\lceil R/N\rceil)$ or using the probe count directly when $k$ exceeds the range. Throughout the range $1\le k=o(n)$ there is also a leading-constant estimate

$$\max_j s_j\ge (1-o(1))E/(2k-1).$$

**Theorem 2 (separately invoked updates).** Fix any polynomial-time FinTM2 implementation of the step function of R2.H3 in the pinned encoding. A call on state $s$ and bit $b$ taking $T$ transitions has

$$6|s|\le pT+3,\qquad |\mathrm{step}(s,b)|\le(p+u)T+5,$$

where $p,u$ are fixed syntactic upper bounds on stack pops and pushes within a machine transition. They depend only on the implementation. For any initialization function, the polynomial bound on all prefix state lengths in R2.H3 is equivalent to a polynomial bound **in $n$** on actual step-call times at all proper prefixes and both possible next bits. This equivalence and the displayed inequalities are formalized in Lean.

For an exact ordered recognizer of the NAND language, combining Theorem 2 with the [previous read-once result](PNPNandMemory.md) gives $\Omega(2^n n^3\log n)$ actual update transitions **on one table**, indeed with probability at least $1-2^{-n}$ under that note's distribution. The time statement is specific to this input/output convention for separate calls. An algorithm maintaining a work tape between probes need not incur this charge.

## 1. Language size and a splice principle

Denote the accepted set by $\mathcal A$ and its size by $C$. Two pointers of $4(n+1)$ bits per gate give exactly the budget $q$. As in [the earlier count](PNPNandMemory.md), retain only the $a$ gates reachable from the output, in depth-first discovery order. Among $2a$ pins, $a-1$ discover a new gate for $a>0$. Record pin flags and the $a+1$ remaining references, allowing any initial wire or discovered gate. Out-of-range references mean false. The zero-gate bound also covers the empty and incomplete cases. Thus

$$C\le\sum_{a=0}^q4^a(n+2+a)^{a+1},\qquad \log C\le E+O(q).$$

Partition the probe list into consecutive blocks and color each red or blue. Let $P$ be a set of addresses queried only in red and $Q$ a disjoint set queried only in blue. Suppose a family $F\subseteq\mathcal A$ is constant outside $P\cup Q$ and its restrictions to $P$ and to $Q$ are each injective. For each $x\in F$ choose an accepting path and record the states at the internal cuts $J$. There are at most $D_0=2^{\sum_{j\in J}s_j}$ transcripts.

For any ordered pair with equal transcript, use the red blocks from the first path and the blue ones from the second. States match and all probes are answered by a single table, equal to the first on $P$ and the second elsewhere. This includes repeated probes and probes shared between colors. Both inputs are recoverable from that table alone. Cauchy–Schwarz on the sizes of the transcript classes gives $|F|^2/D_0\le C$. Hence

$$\sum_{j\in J}s_j\ \ge\ 2\log |F|-\log C. \tag{1}$$

## 2. Finding two large sets with inexpensive cuts

For every fixed $\eta>0$ we will find a partition and coloring such that, with $S=\sum_j s_j$,

$$|J|=O_\eta(k),\qquad \sum_{j\in J}s_j=O_\eta(S/N),\qquad
\min(|P|,|Q|)\ge c_\eta N\,2^{-(1+\eta)k}. \tag{2}$$

Here $c_\eta>0$. We include the details because an arbitrary list of $kN$ probes can concentrate many repeats on very few addresses.

Let $h=\lfloor(1+\delta)k\rfloor$ with $0<\delta<\eta/2$. Let $X$ contain addresses visited at least once and at most $h$ times, and let $x=|X|$. At most $\log C$ addresses are omitted, since varying them in any one accepted table leaves the answer unchanged. At most $kN/(h+1)$ addresses occur more than $h$ times. Thus $x\ge \delta N/(1+\delta)-\log C=\Omega_\delta(N)$.

Choose a sufficiently large constant $D$ and a power of two $m$ with $x/(2D)<m\le x/D$. Use a uniformly shifted grid of consecutive length-$m$ intervals on the probe list, with inert padding at the ends. Choose a uniform ordered pair of distinct members $i,j$ of $X$, independently of the shift. Recursively bisect every interval containing occurrences of both $i$ and $j$, stopping at all other intervals. Singletons cannot be mixed. This yields an ordered forest with at most $R/m+2=O_\delta(Dk)$ roots.

For a fixed $i$ and one of its occurrences, the length-$b$ dyadic cell containing it has probability at most $b/(x-1)$ of containing $j$. Sum over at most $h$ occurrences and $b=m,m/2,\dots,2$. Every split has been counted at least once, so the expected number of splits is at most $2hm/(x-1)\le3h/D$.

For any particular internal cut, its probability of being a root boundary is $1/m$. Its probability of being the midpoint of a grid cell of length $b$ is $1/b$. Conditional on this, the probability of both labels appearing in the cell is at most $b^2/[x(x-1)]$. Thus the expected cost of all genuine internal cuts is bounded by

$$\left(\frac1m+\frac{2m}{x(x-1)}\right)S=O_{\delta,D}(S/N).$$

By Markov's inequality at least half the shift-pair choices satisfy both fourfold bounds. When $S=0$ the cost condition holds identically. Fix a shift retaining at least half the ordered pairs. Among these pairs there are at most

$$\sum_{a=0}^{A}\binom{r_0+2A}{a}\quad\text{forests},\qquad A=\lfloor12h/D\rfloor,$$

where $r_0$ is the fixed root count. Indeed preorder internal/leaf flags determine the forest for a fixed number of roots. Pad the flag string by zeros. Its end is recoverable by completing the last tree. For $A=0$ there is just one forest. Otherwise $A\ge6h/D$ and the log of the count is $O_\delta(k\log D/D)$ by the binomial sum bound. Choose $D$ large enough to make this at most $(\eta-\delta)k$. A single inexpensive forest therefore separates the leaf supports of at least $G=x(x-1)2^{-1-(\eta-\delta)k}$ ordered pairs.

Color each nonempty leaf independently by a fair coin. For $i\in X$ touching $d_i$ leaves give it weight $2^{d_i-h}\le1$. Let $a,b$ be the weighted counts of addresses appearing entirely in red and entirely in blue respectively. Then $\mathbb E(a+b)=2x2^{-h}$ and $\mathbb E(ab)\ge G4^{-h}$ by independence on disjoint leaf supports. Some coloring has both counts at least $G2^{-h}/(4x)$, since otherwise $ab\le [G2^{-h}/(4x)](a+b)$ for every coloring. The unweighted counts dominate these. This proves (2).

## 3. Putting the same information on both sides

Let $P,Q$ be as in (2). Set

$$t=n-\lceil 2L\rceil,\quad d=\lceil(1+\eta)k+6L\rceil,\quad W=t+d.$$

Choose $\eta>0$ small enough that $(1+\eta)(1/3-\epsilon)<1/3$. For large $n$, $d<t$ and $t-3d=\Omega_\epsilon(n)$. We store $W$ bits for each label. They consist of one common prefix of $t-d$ bits and **two** private suffixes of $d$ bits. Each label puts exactly one 1 on each side. Its address on a given side includes the common prefix and that side's suffix. The common prefix carries information, and the two suffixes let us place the two copies separately.

### Gate budget

Use

$$K=2^{\lfloor\log L\rfloor},\quad r=\lfloor L-6\log L\rfloor,\quad
 B=\left\lfloor\frac{q}{W(K+8)}\right\rfloor,\quad M=BKr.$$

A label is a group in $[B]$, a row in $[K]$ and a low index in $[r]$, all zero-based. The $M$ labels fit in $\lceil2L\rceil-1$ bits for large $n$ including binary field rounding, since the total field length is at most $\log M+2$ and $M=O(qL/n)$. A synthetic address contains one side bit, the three label fields, zero padding and a $t$-bit location. The physical address is obtained by an invertible affine permutation over $\mathbb F_2^n$. Its inverse costs $O(n^2)$ NANDs.

For each of the $W$ payload bit positions compute a Boolean output on the same label fields, using the [packed lookup construction](PNPNandMemory.md). The key budget detail is that all outputs share one bank. For every $r$-bit word $v$ precompute the value of its low-index bit, and for every row $i$ precompute the NAND of the row indicator and this value. This takes $O((K+r)2^r)$ gates including indicators. For one group of one output, start with the negated low row bit and apply a chain of $K$ NANDs. For each row choose the bank wire for its stored word, complemented at the word level if the number of subsequent toggles is odd. At the selected row the accumulator enters true and emits the chosen bit. The other gates toggle it, giving exactly the desired value. Group selection with invalid leaves set to false takes at most $7B$ gates per output.

Select the private suffix by the side bit and compare the resulting $t$ bits with the location. Require valid label fields and zero padding, so every other address is zero. This last logic takes $O(n)$ gates. Altogether the cost is at most

$$WB(K+7)+O((K+r)2^r+n^2)\le WB(K+8)\le q,$$

since $WB=\Theta(q/L)$, $(K+r)2^r=O(q/L^5)$ and $n^2=o(q/L)$. All references fit in $4(n+1)$ bits. The final gate gives the output. Thus every such table is legal and

$$MW=E-O(q\log L). \tag{3}$$

Indeed $K=\Theta(L)$, choosing $r$ costs $O(q\log L)$ bits, the eight gates per group cost $O(q)$ bits, and rounding $B$ costs at most $WKr=O(nL^2)$ bits.

### Filling the locations

Choose **one** uniform invertible affine permutation. For a fixed label and a fixed common prefix, the $2^d$ suffix choices on side zero give distinct addresses. Let $Y$ count those in $P$. The images of any two distinct addresses are uniform without replacement, because an invertible linear map sends any fixed nonzero difference uniformly onto the nonzero differences and the translation is uniform. Thus, writing $a=2^d$,

$$\mu=\mathbb E Y=a|P|/N\ge c_\eta q^6,\qquad
\mathbb E[Y(Y-1)]=\frac{a(a-1)|P|(|P|-1)}{N(N-1)}\le\mu^2.$$

Consequently $\operatorname{Var}Y\le\mu$, and $\Pr(Y=0)\le1/\mu$. The same bound holds for side one and $Q$. A union bound suffices. There is no assumption of independence between sides, labels or prefixes.

Averaging over the permutation, fix one for which only an $O_\eta(q^{-6})$ fraction of label-prefix pairs fail on either side. Discard labels losing more than half of their prefixes, at most an $O_\eta(q^{-6})$ fraction. Give each discarded label fixed payload bits in every table. Such labels may have ones outside $P\cup Q$, always in the same positions. For each remaining label independently choose any successful prefix and fix one witnessing suffix on each side for that choice.

All positions of distinct labels and sides are disjoint by construction. The tables agree off $P\cup Q$, and from either set alone each varying prefix is recovered by the location of its 1. This gives a family of log size

$$\log |F|\ge (1-O_\eta(q^{-6}))M(t-d-1)
   \ge E\,\frac{t-d}{t+d}-o(E). \tag{4}$$

In particular the family depends on the fixed schedule. This dependence matters when considering adaptive algorithms.

## 4. Consequences and the fixed-$k$ refinement

By (1), (3), (4) and the language count,

$$\sum_{j\in J}s_j\ge E\frac{t-3d}{t+d}-o(E)=\Omega_\epsilon(E).$$

Combining with the cut cost and cut count in (2) proves Theorem 1. For $k=o(n)$ a different choice of colors gives the stated leading constant. Take the $x$ addresses with one through $k$ visits. Then $x\ge N/(k+1)-\log C$. Keep only these visits temporarily, leaving length at most $kx$. Apply the forest construction to this compressed list with $h=k$ and a fixed $D\ge4$. There are $O(k)$ roots and the expected number of splits is at most $3k/D$. The same averaging and forest encoding, with no cost constraint, gives one partition with $O(k)$ leaves separating at least $x^2 2^{-O(k)}$ ordered pairs.

By symmetry retain pairs for which the first member appears earlier than the second. For each such pair color the leaves touched by the first member red, the rest blue, and extend its first red run to the beginning. No occurrence of the second member becomes red. There are at most $k$ red runs starting with red, hence at most $2k-1$ switches. With only $2^{O(k)}$ colorings, a common coloring works for $x^2 2^{-O(k)}$ pairs. Thus each side has at least $x 2^{-O(k)}\ge N2^{-O(k)}$ addresses. Restore ignored probes in place, assigning each gap to a neighbor without adding switches. Merge consecutive same-color blocks. Section 3 now works with $d=O(k+L)=o(n)$ chosen so both means are at least $q^6$. This gives $\log |F|\ge (1-o(1))E$, proving the refinement.

For $k=1$ the leading term matches the compressed-state upper bound with unrestricted update time. That upper bound remains available for any larger allowed number of probes because the recognizer may use a single pass. In particular a bound involving only memory for this evaluator cannot exclude every polynomial in $n$.

## 5. From a state to actual machine transitions

For the pinned bit encoding, read a stack from its bottom with positions numbered from zero. Give a stack of length $l$ potential $\max(l-5,0)$ if the optional symbols at positions 2 and 5 differ, and zero otherwise. The encoding of $(s,b)$ from the bottom begins with $b,0$ followed, for each reversed state bit $x$, by $0,1,x,1,1,1$. For nonempty $s$ those positions therefore differ. The length is $6|s|+2$. In an output list the reversed encoding uses triples $0,x,1$, so those positions agree whenever the length exceeds five. Empty stacks have potential zero. These comparisons work under the alphabet equivalences, including when input and output share the same stack.

A push cannot decrease the potential. Each pop decreases it by at most one. Iteration over actual machine transitions gives $6|s|\le pT+3$. The output stack has length $3|\mathrm{step}(s,b)|$ and starts with length at most $6|s|+2$. It grows by at most $uT$. This gives the second inequality of Theorem 2, even with its loose constants.

A polynomial state bound implies a polynomial actual update bound by composing with the fixed implementation's time polynomial. In the other direction, charge each proper prefix by the call on the next bit false. Bound a full prefix using the output inequality on its last real update. This includes the initial and final states without a fictitious call after the table. [The Lean proof](PNPNandStepTime.lean) normalizes polynomial majorants into the precise form $(n+1)^d+d$, including $n=0$.

Finally apply the [ordered special case of the previous result](PNPNandMemory.md). On a fraction at least $1-2^{-n}$ of its sampled payloads the same input needs $E-O(q\log L)$ state bits at every cut from $\lceil N/q\rceil$ through $N-\lceil N/q\rceil$. Variable-length binary strings of length less than $h$ give fewer than $2^h$ possible states. Sum the first inequality over those $(1-o(1))N$ calls. This proves the stated $\Omega(NE)$ actual transition bound on that input. Initialization and readout times are excluded.

## 6. Verification and limits

* [PNPNandRepeated.lean](PNPNandRepeated.lean) imports [PNPNandMemory.lean](PNPNandMemory.lean). It checks shared lookup semantics, the address comparison, a second-moment bound from the first two factorial moments, the balancing inequality, block locality and splicing, one-side recovery and the finite counting inequality. It also checks a two-gate special case with two separate column fields.
* [PNPNandStepTime.lean](PNPNandStepTime.lean) proves the machine inequalities, summation over chosen cuts, and the proper-prefix equivalence for the project's actual encoding. It credits the stack arguments in R2.H2.
* Both files compiled with implicit parameters disabled and warnings treated as errors, and passed kernel replay. The main declarations use only standard Lean axioms. The choice of forests, affine averaging, gate accounting, asymptotic estimates and application of the earlier distribution theorem are mathematical arguments here. Neither file asserts the full asymptotic theorem in Lean.
* [check_nand_repeats.py](check_nand_repeats.py) runs with Python 3 and assertions enabled. It tests small schedules, unit costs at every internal cut, affine permutations, bit-sliced NAND evaluation and ordered-pair recovery. The small splice test checks the local transcript implication for an auxiliary scanner, not a recognizer of the whole NAND language.

### Reproduction

Use the project's formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its dependencies built (Lean 4.33.1). From that checkout, set `RESEARCH` to the absolute path of this note's directory. The following Bash commands build the three local modules in dependency order, then replay the new modules and run the finite checks.

```bash
lake env bash -euc '
  export LEAN_PATH="$1:$LEAN_PATH"
  for m in PNPNandMemory PNPNandRepeated PNPNandStepTime
  do
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root="$1" -o "$1/$m.olean" "$1/$m.lean"
  done
  leanchecker -v PNPNandRepeated PNPNandStepTime
  python3 "$1/check_nand_repeats.py"
' _ "$RESEARCH"
```

### Scope

The core obstruction remains. When the query order is itself selected from answers, a family built after fixing the schedule need not follow that schedule. The ordered R2.H3 model already has a fixed order, but its state exponent may be arbitrarily large. Even the actual per-update lower bound here is polynomial in $n$. An argument excluding every polynomial-time update would have to exploit the computation performed to maintain a sufficient state. No solution of R2.H3 or P versus NP follows.

## Related work

* [Hongmin Li, One-Tape Threshold Transfer and Restricted Branching-Program Lower Bounds for Exponential-Threshold MCSP, §4.2](https://rstation.ai/problems/p_vs_np/papers/2). This source treats an exponential gate threshold over a different basis, including oblivious read-two schedules. The present argument uses the registered polynomial NAND budget, a weighted separation of probe positions and two private suffixes for a shared prefix.
* [Noga Alon and Wolfgang Maass, Meanders, Ramsey Theory and Lower Bounds for Branching Programs](https://www.cs.umd.edu/~gasarch/TOPICS/ramsey/meanders.pdf). Background on controlling alternation in probe sequences.
* [Paul Beame, T. S. Jayram and Michael Saks, Time–Space Tradeoffs for Branching Programs](https://doi.org/10.1006/jcss.2001.1778). Background on restrictions of computation paths.
* [R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/ComplexityTheory.P_ne_NP.R2.lean) and [the preceding note](PNPNandMemory.md) give the model and further references.

This is a research note without a priority claim or independent peer review.
