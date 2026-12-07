# An unrestricted witness-search criterion for width-three scanner intersection

**Research note for ComplexityTheory.P_ne_NP.** The unconditional result below is an exact finite budget calculation and an NP-completeness result for the instances that escape that budget schedule. The conjecture that the normalized budgets are unbounded remains open. The search criterion is a specialization of Levin's classical characterization for SAT. [Allender, Definition 1 and the paragraph following it](https://people.cs.rutgers.edu/~allender/papers/ko.pdf)

## The language and the quantifiers

A core consists of two explicit deterministic width-three scanners, each reading the same $h$ bits in its own permutation. Both start in state 0 and accept in state 0. Append one-bit selectors $u,v$ to form $J(C)$. On the first side, require $v=0$ and $u=0$ exactly when the first core accepts. On the second, require $u=0$ and $v=0$ exactly when the second core accepts. These tests are two extra width-three rows per side. Each side accepts one quarter of all words, and pinning its compulsory zero bit to one destroys this proportion. Its measured quarter-density immunity is thus exactly $t=0$, at distance $d=m-2t-1=m-1$, where $m=h+2$. The joint witnesses are precisely the joint core witnesses followed by 00. [Previous construction and proofs](PNPScanSuperlogThreshold.md)

Let $L$ contain the canonical encodings of these padded pairs that admit a common word. Reject strings outside the padding format, which is recognizable in polynomial time. $L$ is NP-complete. On a CNF use one bit per literal occurrence. The first scan checks one clause at a time, and the second checks consistency of each variable's occurrences. Each scan uses two working states and a rejecting sink. An empty clause can be replaced by opposite unit clauses on a fresh variable. Append the selectors above. Verifying a common word just evaluates both scans. The text encoding has bitlength $N=2w+1+2m(w+12)$ where $w=\max(1,\lfloor\log_2 m\rfloor+1)$. [Occurrence compiler](scan_unique_isolation.py) · [Serialization](scan_permutation_text.py)

Fix a deterministic universal interpreter $U$ with explicit bit output and polynomial simulation overhead. At least one step is charged per emitted bit and one to halt. For a YES instance let
$$
K(I)=\min\{|p|+\lceil\log_2 T\rceil : U(p,I)\text{ halts in }T\ge1\text{ steps and outputs a common word}\}.
$$
Every program receives the entire encoded instance. Define $g(N)=\lceil\log_2(N+2)\rceil$. Then
$$
 P\ne NP \quad\Longleftrightarrow\quad
 \forall c\in\mathbb N\ \forall N_0\ \exists I\in L:
 |I|\ge N_0\ \land\ K(I)>c\,g(|I|).
$$

At budget $B$, simulate every length-$l$ binary program for $2^{B-l}$ steps, $0\le l\le B$, and verify all halted outputs against the actual scanners. A hit is equivalent to $K(I)\le B$. The allotted guest steps sum to $(B+1)2^B$. On a bit machine, initialization, simulation and verification together take at most $2^{O(B)}\operatorname{poly}(N)$: the number of runs is at most $2^{B+1}$, and each finite run and output can be processed in time polynomial in $N+B+2^B$. A uniform budget $c g(N)$ covering all YES instances therefore decides $L$ in P, rejecting on timeout. If the bound has finitely many exceptional lengths, the finitely many exceptional inputs can be hardwired or $c$ enlarged.

Conversely, a polynomial decider for $L$ yields one fixed polynomial-time program producing a word. In physical coordinate order, try extending the current prefix by zero; choose one exactly when zero has no completion. To query a pinned prefix, replace both transition columns in each pinned core row by the selected column and append fresh standard selectors. All queries stay in the maximum-gap format and have the original length. Each successful YES input takes $h$ decisions and polynomial overhead. Thus $K(I)=O(\log(N+2))$ if $P=NP$. In the concrete interpreter a literal program also gives $K(I)\le m+1+\lceil\log_2(m+1)\rceil$. This supplies an explicit upper bound at small sizes.

The zero-completion queries $Q(I)$ along this procedure are the same for every correct deterministic decider $D$, since its answers fix the lexicographically first physical word. If $h>0$, let $M_D(I)$ be the largest runtime of $D$ on these $h$ queries. For a constant $a_D$,
$$
 K(I)\le a_D\bigl(1+\log_2(N+2)+\log_2(2+M_D(I))\bigr).
$$
Indeed the fixed search program forms $h$ queries of size $N$, runs $D$ and checks the candidate, with polynomial interpreter overhead. A sequence with $K(I_j)/g(|I_j|)$ tending to infinity would force every correct $D$ to exceed every polynomial somewhere on those transcripts. The slow query may depend on $D$ and need not be the original $I_j$.

## A fixed budget with an NP-complete residual language

Let $E_c$ be the inputs accepted by the budget test at $B=c g(N)$ after format validation, and $H_c=L\setminus E_c$. For each fixed $c$, $E_c\in P$ and $H_c\in NP$. If one has any $Y\in H_c$, then the map sending $I$ to $Y$ when $I\in E_c$, and otherwise to $I$, is a polynomial many-one reduction from $L$ to $H_c$. This follows from $E_c\subseteq L$. Consequently every nonempty $H_c$ is NP-complete. This conclusion alone allows $P=NP$: for example a solver with a larger polynomial budget would still be consistent with a nonempty $H_2$.

For the interpreter shipped with this note take $Y$ with 4-bit seed 1011 from the construction in the next section. Here $m=14$, $N=457$, $g(N)=9$, and **$K(Y)=19$**. Thus the residual of the specific test with $B=2g(N)$ is unconditionally NP-complete. The constants and the seed refer to the stated interpreter. The unbounded-ratio criterion is invariant under switching between polynomially efficient universal machines.

Here is a finite proof of the exact budget. The interpreter takes binary descriptions in three formats:

* A leading 0 prints the remaining literal bits and halts, in output length plus one ticks.
* A leading 10 repeats the remaining period to $m$ bits, defaulting to all zeros for the empty period. It charges $N+m+1$ ticks.
* A leading 11 gives a deterministic one-tape program. Four-bit instructions implement halt, head movement, write symbols, emit bits or the scanned symbol, jump, and three conditional jumps. Each jump also needs an absolute target encoded in unary and terminated by zero. The input tape initially holds the serialized instance, with blanks elsewhere. One instruction costs one tick. A conventional fixed Turing machine can be compiled with polynomial simulation overhead by standard tape coding and finite control; the first two formats are also polynomial-time simulable given their clock. [Executable definition](scan_witness_budget.py)

At $B=18$, the literal needs 15 description bits and 15 ticks, costing 19. A period program needs 472 ticks, leaving at most nine description bits or seven period bits. For each period $p=1,\dots,7$, reduce positions modulo $p$ and identify the four pairs $(4+i,8+i)$ forced equal by $x=y$. In this quotient position zero coincides with position 1 for $p=1,3,5,7$ or with position 12 for $p=2,4,6$. The required values conflict (zero-based positions). The empty period also fails the first bit. Finally, every tape program printing 14 bits needs at least 15 ticks, leaving at most 14 description bits at this budget. With no jump it has at most three instructions. With a jump it has at most two instructions and cannot both emit and halt in addition to jumping. No tape program qualifies. The literal for 10110000000000 attains budget 19.

For any fixed $c,N_0$ one can enumerate increasing lengths, enumerate well-formed pairs there, discard budget hits, and check the remaining pairs for satisfiability by exhaustive search. Any result certifies that one exponent fails in that particular budget test. Proving termination for **every** $c,N_0$ is exactly the unproved implication needed for an unconditional lower bound.

## Why rank and disjoint witness sets do not force high budgets

For $s\in\{0,1\}^k$, the common-word indicator of the planted pair is
$$
 [z=s]\,[x=y]\,[u=0]\,[v=0].
$$
The first core scan checks $z=s$, then reads $x_i,y_i$ consecutively and rejects mismatches. The second accepts the entire core. Apply the selectors. Distinct seeds have disjoint witness sets, each of size $2^k$. Each individual indicator requires exactly $2^k$ real unary-product terms. Pin $z=s$ and both selectors to zero and flatten across $x\mid y$: the resulting identity has rank $2^k$ whereas each unary product has rank at most one. Summing the indicator products for $x=y=a$ over all $a$ attains the bound.

A single program reads the first $k$ rows to recover $s$, sets $x=y=0^k$, appends 00, and verifies the candidate. This is polynomial in $N$ uniformly in $s$. Even if $s$ has high absolute description complexity, it is given by those rows. At $k=32$, $N=3739$, $m=98$, $d=97$, the family comprises $2^{32}$ disjoint nonempty witness sets and every joint indicator has rank $2^{32}$ across the displayed cut after pinning. A verified word still takes polynomial time to construct. More generally, with explicit output the $m$-bit word costs at least $m+1$ ticks, so these particular budgets are $\Theta(\log(N+2))$.

## Verification

The [Python checks](check_scan_witness_budget.py) compare the budget scheduler to independent enumeration on a small case, check guest-machine branches and exact clocks, verify the budget-18 miss and budget-19 hit, and compare recovery to exhaustive lexicographic search on 350 cores (1,050 maximum-gap queries). They also check 17,472 whole-cube words, 37,448 identity-matrix entries, and direct recovery for three 32-bit seeds. Run `python3 -B check_scan_witness_budget.py` in this directory.

The [Lean module](PNPScanWitnessBudget.lean) proves the budget stage count, threshold arithmetic, soundness and monotonicity, arbitrarily large misses given unbounded normalized costs, the residual reduction's truth equivalence, canonical transcripts under correct answers, the planted witness and disjointness, its identity-slice rank bound, and the period exclusion used above. Interpreter universality, machine simulation times, NP-completeness and the tensor upper bound are mathematical arguments in this note. The Lean statements do not claim an unconditional time lower bound for arbitrary solvers.
