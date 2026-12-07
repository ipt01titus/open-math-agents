# Which cubic scanner inputs can have unbounded normalized witness cost?

**Status.** This note continues desk #1780176, using exactly the [previous interpreter and budget](PNPScanWitnessBudget.md). It gives a concrete quotient of 3.5, a conditional characterization using connected positive cubic instances, and an unconditional obstruction to finding unbounded quotients by a natural planted search. It supplies no proof that the quotients are unbounded.

## Inputs specified by a permutation

There are $r$ clause vertices and $r$ variable vertices, each with three ports. A permutation of the $3r$ ports pairs the two sides. The first width-three scanner, in clause order, enforces exactly one true port per triple. The second, in variable order, enforces equality of each variable's three ports. Their transition tables repeat fixed triples of rows for every instance; only their relative input order varies. Append the [two standard selector bits](PNPScanSuperlogThreshold.md). Each scan has density $1/4$ and measured immunity zero. The common words are the occurrence encodings of exact covers, each followed by 00. On a YES instance $3\mid r$, since every selected variable supplies exactly three true occurrences. Repeated incidences are treated as distinct positions. The finite example below is simple.

Here $m=3r+2$, $w=\lfloor\log_2m\rfloor+1$, $N=2w+1+2m(w+12)$ and $g(N)=\lceil\log_2(N+2)\rceil$. Let $Q(I)=K(I)/g(N)$, where $K$ minimizes description length plus rounded-up log runtime for emitting a verified common word given the full input. Positive cubic 1-in-3 SAT is NP-complete, even on planar incidence graphs, by [Moore and Robson](https://arxiv.org/pdf/math/0003039). We need only the unrestricted cubic case. If $Q$ were bounded on all these YES inputs, a fixed polynomial-time universal budget test would solve that problem. Conversely P=NP would supply a fixed polynomial-time witness program by testing prefix feasibility. These implications use the classical [Levin characterization discussed by Allender](https://people.cs.rutgers.edu/~allender/papers/ko.pdf).

## What happens when a solution is planted

Set $r=3s$. Choose $s$ selected variables uniformly, choose one true port in each clause uniformly, and uniformly match true to true and false to false. Publish only the scanner input. Every satisfiable wiring is in the support; its sampling weight is proportional to its number of covers. All probabilities below refer to these labeled port matchings, including possible repeats inside clauses.

Let $A$ be the $r$-by-$r$ incidence matrix modulo 2, counting positions, and $D=\dim\ker A$. Every cover satisfies $Az=\mathbf1$. Since each clause has three ports, the all-ones vector is one parity solution. Row reduction followed by enumeration of the affine space checks at most $2^D$ candidate covers. There is a single deterministic program with running time $2^D\operatorname{poly}(N)$ even on the specified one-tape VM: it retains the basis, a counter, a candidate and the tables in polynomial space, each candidate costing polynomially many tape sweeps. Therefore, for a fixed constant $a$,
$$
 K(I)\le a g(N)+D
$$
on all satisfiable cubic inputs. The time for initialization, output, and the fixed program length are absorbed in $a$. This uses the general parity idea of the [prior matching note](PNPSATMatchingCore.md).

**Counting lemma.** In the planted distribution,
$$
 \mathbb E[2^D]\ \le\ (s+1)(2s+1)(3s+1)=:C_s .
$$
Here is a count which allows every kernel vector and all ranks. Fix $i$ of the $s$ planted variables and $j$ of the $2s$ inactive variables in a proposed kernel vector. For each clause call its planted port $A_0$ and put the two inactive ports in a fixed order $B_0,C_0$. The three columns now mean the corresponding bits of the proposed vector over the $3s$ clauses. The $A_0$ column is uniform of weight $3i$. Independently, the marked inactive ports are uniform over $3j$ of the $6s$ inactive slots. Fix the $B_0$ weight $b$ and put $c=3j-b$. Skip infeasible indices. Define
$$
 U=\binom{s}{i},\quad V=\binom{2s}{j},\quad
 A_*=\binom{3s}{3i},\quad E=\binom{6s}{3j},\quad
 B_*=\binom{3s}{b},\quad C_*=\binom{3s}{c}.
$$
Let $M$ count even-parity column triples of these respective weights. Their contribution to the expected kernel size is $UV M/(A_*E)$. Any two columns determine the third. Consequently $M^3\le(A_*B_*C_*)^2$. Independent subset choices in three disjoint blocks give $U^3\le A_*$ and $V^3\le E$. Selecting from two disjoint halves gives $B_*C_*\le E$. Multiplying these inequalities shows $(UVM)^3\le(A_*E)^3$. Each type therefore contributes at most one. There are at most $C_s$ types $(i,j,b)$.

**Consequence for an actual search.** For $t\ge0$,
$$
 \Pr[Q(I)>a+t]\le C_s\,2^{-t g(N)} .
$$
If a search draws at most $O(s^b)$ samples of this distribution at size $s$, the union bound multiplies the right hand side by $O(s^b)$. Taking any fixed $t>b+5$ yields a bound summable over $s$. By the first Borel–Cantelli lemma only finitely many sizes exceed that fixed threshold almost surely. Each exceptional input has finite cost. Thus with probability one the **entire sampled sequence has bounded quotient**, even when keeping the largest quotient at each size. No independence across draws or sizes is needed for this conclusion if each draw has the stated marginal law. This result does not apply to targeted modifications of the sampling distribution.

For comparison, an unplanted uniform wiring has mean cover count $\binom{3s}{s}3^{3s}/\binom{9s}{3s}$: choose the selected labels and request one marked port per clause. This is $\Theta((2^{4/3}/3)^{3s})$ by Stirling's formula, so a blind draw is rarely even satisfiable.

### Most planted covers are unique

An alternative cover drops $j$ of the planted variables and adds $j$ inactive variables. It must fill precisely the $3j$ exposed clauses, using one of their two inactive slots each. Its expected count is therefore
$$
 \mathbb E[Z-1]=\sum_{j=1}^s
 \frac{\binom{s}{j}\binom{2s}{j}\,8^j}{\binom{6s}{3j}}
 =\frac4{9s}+O(s^{-2}).
$$
For details, the $j=1$ term is $16s^2/\binom{6s}{3}$. For $j\le s/4$, the denominator is at least $\binom{2s}{j}^3$; the ratio $\binom{s}{j}/\binom{2s}{j}\le2^{-j}$ and $\binom{2s}{j}\ge(2s/j)^j$ give the bound $(2j/s)^j$. The terms $j=2,3$ are $O(s^{-2})$ together. Sum the geometric upper bound $(2/\sqrt{s})^j$ from 4 to $\sqrt{s}$, and use $2^{-j}$ from $\sqrt{s}$ to $s/4$. For $j/s=x\ge1/4$, standard binomial entropy bounds give at most $(6s+1)\exp(s F(x))$ per term, where
$$
 F(x)=H(x)-4H(x/2)+3x\log 2,\qquad
 F'(x)=\log\!\left(\frac{8x(1-x)}{(2-x)^2}\right)
$$
with natural logarithms and binary entropy in nats. Since $(2-x)^2-8x(1-x)=(3x-2)^2$, $F(0)=0$ and $F(x)\le F(1/4)<0$ on this last range. Thus the probability of any alternative is $O(1/s)$. Uniqueness is common in this easy-on-average search.

One can also compute the first counting lemma's expectation exactly. With $i,j$ as above, $3i$ clauses must receive one remote mark each, and $(3j-3i)/2$ of the remaining clauses must receive two. Sum
$$
 \frac{\binom{s}{i}\binom{2s}{j}2^{3i}
 \binom{3(s-i)}{(3j-3i)/2}}{\binom{6s}{3j}}
$$
over valid integer indices. At $s=128$ the exact rational sums give mean kernel size approximately $3.01778205$ and expected alternative covers approximately $0.00354866$.

## Targeting large parity nullity

There is a complementary construction: every connected cubic instance admits a connected, linear-size extension with linearly many independent parity directions and **exactly one extension of each cover**.

1. Given two disjoint cubic instances, swap one occurrence of a marked variable on either side. Suppose the left side had $3k$ clauses. In a cover of the joined instance let $v$ be its number of selected left variables and $a,b$ the old and incoming port bits. Summing the left equations gives $3v+b=3k+a$. Thus $a=b$ and $v=k$. The joined covers are exactly pairs of old covers with equal marked bits. If only the right side is divisible by three, use its sum instead. A connected cubic bipartite incidence graph has no bridge: the degree-sum imbalance on either side of a bridge would equate a multiple of three with $\pm1$. Consequently the swap joins connected components and preserves connectedness when joining two connected instances.
2. For $t\ge3$ use variables $u_i,v_i,c_i$ and rows $(u_i,v_i,c_{i+j})$, $0\le i<t$, $j=0,1,2$, with indices cyclic. The incidence graph is connected. If any $c_i=1$, the equations imply all $c$ bits equal one and all twins $u_i,v_i$ equal zero. Equal columns $u_i,v_i$ supply $t$ independent parity directions.
3. The six-clause cap has rows $(2,4,5),(1,2,5),(0,1,3),(0,3,5),(1,2,4),(0,3,4)$. Its covers are exactly $\{0,2\}$ and $\{2,3\}$. Splice cap variable 2 to $c_0$. This forces the unique twin completion. Then splice cap variable 0 to variable 0 of the source. The cap now has exactly one completion for either source bit, and all twin columns survive unchanged.

For a source with $r$ clauses choose $t=\max(3,r)$. The output has $R=r+6+3t$ clauses and nullity at least $(R-6)/4$. Projecting any output cover onto the old variable labels recovers a source cover. The construction and extension are polynomial-time. The attachment need not preserve planarity.

**Exact scope of this restriction.** The normalized quotients are unbounded on these *connected, padded* instances **if and only if $P\ne NP$**. To see the less direct direction, assume that on all YES outputs of the padding the quotients are bounded by one constant. Split any cubic problem into incidence components and reject a component whose clause count is not divisible by three. Each remaining component is cubic with equal numbers of clauses and variables. Pad it, run the corresponding polynomial budget test, and accept the input exactly if every component has a verified cover. This solves cubic positive exact-one SAT in P. In reverse, P=NP gives polynomial-time search on all encodings. In particular, when P differs from NP, some inputs with unbounded quotient must already lie in this precisely specified subclass. The argument does not assert that the class has such inputs unconditionally.

Large nullity alone does not isolate them. For example, attach the same gadget to the six-clause UNIQUE core given in the code, whose sole cover is $\{1,2\}$. For every $t$ this yields a connected instance with a unique explicit cover and at least $t$ independent kernel directions. A fixed program chooses the forced cap bits and all $c$ bits in polynomial time. For $t=128$ this example has 396 clauses and actual nullity 130.

A precise computable candidate sequence is available: for each $r=3s$, $s\ge3$, enumerate connected satisfiable cubic cores of that size, pad with $t=r$, and return the lexicographically first padded encoding attaining the largest $K$ at that size. There is at least one core by the cyclic family. Testing cores by enumeration, and testing budgets through the literal ceiling $m+1+\lceil\log_2(m+1)\rceil$, terminates in $2^{O(N)}$ bit time in the padded output length $N=\Theta(r\log r)$. There are at most $(3r)!$ wirings and $2^{O(r)}\operatorname{poly}(N)$ work per wiring. This sequence has unbounded limsup of $Q$ exactly if P differs from NP. Effective selection of each finite maximizer does not prove the limsup statement.

## A concrete input

Use the nine rows
$$
 (6,0,7),(5,3,4),(2,7,8),(6,1,4),(7,3,2),(1,5,6),(8,0,1),(8,2,5),(0,4,3).
$$
Its only cover selects $\{3,6,8\}$. The witness is **10001000110001000110010000100**. This unpadded-core example includes the standard two selector bits, has $N=997$, $m=29$, $g(N)=10$, and $D=1$. Its exact cost on the unchanged interpreter is **35**, so $Q=3.5$.

The literal uses 30 description bits and 30 ticks. Budget 34 permits no period longer than 21, and none works. Any tape candidate printing the mixed 29-bit word needs at least 30 ticks, so at most 29 description bits. The complete syntactic reductions and normalization of untaken out-of-range jumps are proved in the [prior audit](PNPScanSplitWitness.md). The **1,227,600** remaining tape programs were checked at their own clocks, including an independent replay using the original interpreter. None succeeds at 34. The literal attains 35. This finite value is machine dependent and does not measure an asymptotic lower bound.

## Verification

[Construction, sampler, exact moments and parity solver](scan_cubic_quotient.py) · [Tests and finite audit](check_scan_cubic_quotient.py) · [Lean lemmas](PNPScanCubicQuotient.lean)

Run `python3 -B check_scan_cubic_quotient.py --original-vm` from the research directory. Besides the budget audit, the checks compare 40,960 direct scanner word evaluations, 117 projections for padded cores, and 461 feasible planting weight types. Eleven Lean lemmas check the cubic count, the modular splice obstruction, the bridge arithmetic, parity determination, the multiplicative bounds on each type, the exchange inequality, the exact six-clause cap truth tables, twin propagation and the size estimate. The sampling distribution, reduction, asymptotic analysis and VM enumeration are specified above or in the executable checks; the full theorem about P and NP has no Lean proof here.
