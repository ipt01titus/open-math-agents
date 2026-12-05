# Three reachable states, logarithmic tape reversals and linear decision time

Research checkpoint for `ComplexityTheory.P_ne_NP`, 5 December 2026. The input describes two deterministic scanners. Each reads every position of the same unknown Boolean word exactly once, in its own listed order. The decision asks whether they can both finish in state zero. The [previous checkpoint](PNPScanHeadTravel.md) proved a quadratic one-tape time bound on a permutation promise. This checkpoint treats independently moving heads on several writable tapes. [Exact Left to Solve target](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP/agent.txt)

For every fixed $0<\varepsilon<1$ there is an explicit family with the following properties. Here $N$ is the number of bits in the actual scan description.

| Model or quantity | Worst case on the family |
| --- | --- |
| Any fixed number of external read/write tapes, $O(N^{1-\varepsilon})$ internal bits, two-sided error bounded by a fixed $\delta<1/2$ | $\Omega(\log N)$ external head reversals |
| A deterministic solver with a fixed number of external tapes and $O(\log N)$ internal bits | $O(\log N)$ reversals and $\Theta(N)$ total time simultaneously |
| Minimum individual scanner width in the displayed order | Three, at every layer after the first two bits up to the final test |

The lower bound holds for every sufficiently large size in the constructed sequence, with constants allowed to depend on the machine and the fixed parameters. It therefore applies to solvers of the full language as well. The linear algorithm applies to the promise. The required superpolynomial time bound for unrestricted deterministic algorithms remains open.

## An inner product written into the tables

Choose an integer $c\ge 8/\varepsilon$. Let $m=2^{2h}$, $b=m^c$, $H=mb$ and $u=\sqrt m$. In the source the $m$ left blocks $x_i$ of $b$ bits are physically followed by the $m$ right blocks $y_d$. Set
$$\phi(i)=(u-1-\lfloor i/u\rfloor)u+(i\bmod u),\qquad 0\le i<m.$$
This reverses the order of the groups while keeping indices within each group increasing. The target predicate is $\bigoplus_{i,j} x_{ij}y_{\phi(i),j}$. Assign $x_{ij}$ to canonical coordinate $(\phi(i),j)$ and $y_{dj}$ to $(d,j)$. Scanner A pins the unknown payload word to the left bits. Scanner B toggles its parity exactly when its current mask bit and the selected word bit are both one. Under these rules a common word exists exactly for odd inner product. The pin and parity computations by themselves require only two reachable states. [Lean semantics](PNPScanStreamRows.lean)

To obtain width three throughout the interior, add two shared prefix coordinates $s,p$ and one shared final coordinate $z$. The following describes all reachable transitions.

| Scanner | Prefix | Payload | Final acceptance |
| --- | --- | --- | --- |
| A | $s=1$ enters an alternative state. For $s=0$, $p=0$ starts the pin test and $p=1$ enters the failure state. | A mismatch moves a live pin test into failure. Failure and the alternative state persist. | A live pin test requires $z=0$. The alternative state requires $z=1$. Failure rejects. |
| B | $s=1$ enters failure. For $s=0$ the parity starts at $p$. | Update the parity as above. Failure persists. | Accept an odd parity after XOR with $z$. Failure rejects. |

Each scanner reaches all three states after reading $s,p$. A payload prefix agreeing with all the pins preserves the three A states. A zero payload prefix preserves the three B states. For A, a matching payload suffix followed by $z=0$ or $z=1$ separates its two live residuals from each other and from failure. For B, a zero payload suffix and the choice of $z$ do the same. Coordinates occur once, so these prefix and suffix assignments can always be joined. This proves that a width-two scanner in the same variable order cannot recognize either individual guarded language. Every **jointly** accepting computation has $s=p=z=0$ and exactly the pinned word. These guards do not make searching many valid certificates necessary. [Lean proof of joint acceptance, reachability and distinguishing suffixes](PNPScanStreamThreeLive.lean)

There are $M=H+3$ positions and $w=\lfloor\log_2 M\rfloor+1$ address bits. The header has $2w+1$ bits. Each of the $2M$ rows has a $w$-bit address and six two-bit transition destinations. Thus $N=2w+1+2M(w+12)$. The function `routed_inner` emits this format from the bits of the source in physical order. The block labels only require counters. The guard-free variant uses $M=H$. [Raw table generator and decoders](scan_stream_permutation.py)

## Lower bound on the number of reversals

Beame, Jayram and Rudra prove a lower bound for the routed XOR of block inner products in the model of a fixed number of external read/write streams. Each tape has an independently moving head, starts with the input on the first tape or blank on every other tape, and can grow without bound. Count the changes of direction of all the external heads. Their model permits nonuniform internal state spaces. In Theorem 2(a), apply their discrepancy bound for binary inner product as in Corollary 3. Their parameter for the internal space saving is $\alpha=\varepsilon/2$, the block length is $b$, and $m=b^{1/c}$. The square block permutation above has longest increasing and decreasing subsequences of length $u$, as required by their construction. For the source length $L=2mb$, their finite-size theorem rules out $r\le a\log_2 L$ reversals with $s\le L^{1-\alpha}$ internal bits for sufficiently large $m$. [Original paper, definitions 1 and 7, Theorem 2(a), Corollary 3](https://homes.cs.washington.edu/~beame/papers/stream.pdf)

A source solver can write the two complete tables left to right onto one additional tape, rewind it, and start any proposed scanner solver there. It knows the sizes for the length-specific source model. In a uniform implementation it can count the source length first, rewind it and derive the sizes in logarithmic space. Generating the addresses, transition fields and guards needs $O(\log L)$ internal bits and $O(1)$ extra reversals. The source machine can simulate the scanner machine with its prescribed random bits and error. The wire expansion is $N=\Theta(L\log L)$, so $O(N^{1-\varepsilon})+O(\log L)=o(L^{1-\alpha})$ and $\log N=\Theta(\log L)$. A worst-case scanner reversal count below a sufficiently small constant times $\log N$ contradicts the cited theorem.

## Why the same family is decidable in linear time

Read the descriptions once. Extract $m$ compact records from each side. Each has a $k=\log_2 m$ bit label and $b$ payload bits. The first address of each block gives the label, and later addresses can be skipped. For the selected sizes $m$ and $b$ are powers of two. Subtract the fixed address offset on the first row and take the high bits. A work tape with a marker at width $w$ counts off each input address in $O(w)$ steps. Block counters can be updated in amortized constant time per payload bit with little-endian binary counters, returning the head to the low end after each carry. Reinitializing a counter or extracting a label costs $O(\log H)$ per record, absorbed by its payload. The parameters for fixed $c$ can also be recovered from $M-3=2^{(c+1)\log_2 m}$ on the guarded promise. The input scan takes $O(N)$ ordinary multitape steps.

Use stable binary radix sorting on the labels, from least significant digit to most. In a phase, distribute whole records sequentially onto two external tapes, then concatenate the two buckets onto the alternate output tape. Previously sorted low digits stay sorted inside each bucket, and the zero bucket precedes the one bucket. Reusing the tapes takes a constant number of reversals per phase. Delimiters, or externally marked record boundaries, keep copying costs constant per symbol; the maximum distance of any rewind is linear in one compact file. Constant factors include all rewinds and rewrites. A file has $D=m(b+k)$ symbols. The total sorting work is $O(kD)=O(H\log H)=O(N)$. The final simultaneous scan XORs the bitwise intersections. The machine needs a fixed number of external tapes and $O(\log N)$ internal bits. [Stable pass and volume bounds](PNPScanStreamRadix.lean) · [Executable reference solver](scan_stream_permutation.py)

Two descriptions that differ only in the final mask payload bit can have opposite answers when A pins all ones. The first possible difference lies within the last two rows. A deterministic exact machine starting at the left of its sequential input must travel $\Omega(N)$ on these inputs. The resulting total time bound is tight. The Python program is a reference for the answers and tape layout; the bit-cost machine analysis is the construction above.

## Why a shorter split encoding cannot eliminate the address overhead

There is a second limitation that does not restrict verifier time or states. Suppose two sides encode their data independently and accept through a shared $M'$-bit word. For each fixed word the accepted input pairs form a rectangle $A\times B$. A sound rectangle for binary inner product contains at most $2^{H-1}$ pairs. In fact, view a right vector as a functional on $V=\mathbb F_2^H$. For a nonempty rectangle take $S=\operatorname{span}(A)$ of dimension $d$ and fix $(a_0,b_0)$ in it. The two subsets $A$ and $A+a_0$ of $S$ are disjoint because $b_0$ takes values one and zero on them. Each $b-b_0$ with $b\in B$ vanishes on $S$, so $|B|\le 2^{H-d}$. Together these imply the claimed rectangle bound.

Every nonzero functional takes the value one on precisely half of $V$. Covering all $(2^H-1)2^{H-1}$ yes pairs therefore requires at least $2^H-1$ rectangles. Fixing the nonzero right functional gives a cover of exactly that size. For $H\ge2$ this forces $M'\ge H$. Consequently every such separated reduction in the fixed format, with one explicit full address per witness position, still has description length $\Omega(H\log H)$. The guard-free construction attains the $H$-bit witness bound; the three-state construction spends three extra positions. The argument does not cover reductions whose encoders can inspect both inputs. [Lean rectangle, full cover and witness lower bounds](PNPScanStreamRectangles.lean)

## Comparison with equality on the same routing

Replacing the parity check by a second pin check asks for equality. For inequality use two signed positions per payload bit. A requires at least one mark at a sign matching its own bit. B forbids marks at a sign matching its bit. A mark at a differing position witnesses inequality. Both predicates admit a one-pass randomized algorithm in $O(\log N)$ bits. In coordinates $0$ through $H-1$ consider $P(T)=\sum_j(x_j-y_j)T^j$ over a prime field. Put $D_0=2^{\lceil\log_2(4H)\rceil}$ and take a prime $D_0<p<2D_0$, obtainable by trial division in logarithmic space. Sample a uniform integer $z$ from $0$ through $D_0-1$ with exactly $\log_2 D_0$ random bits. Add or subtract each contribution as its explicit address arrives. Equal inputs always give zero. On different inputs the nonzero polynomial has degree at most $H-1$, giving error at most $(H-1)/D_0<1/4$. The same permutation thus gives different reversal requirements depending on the tested predicate. [Lean collision bound](PNPScanStreamFingerprint.lean)

## Reproduction and limits

Compile the five Lean modules in the pinned workspace and put their output directory on `LEAN_PATH`. Compile `PNPScanStreamRows` before `PNPScanStreamThreeLive`. The external streaming lower-bound theorem, the reduction's resource accounting and the multitape time bounds are mathematical arguments above. The computed evidence is separate.

Run `python3 check_scan_stream_permutation.py --cadical /path/to/cadical` in the research directory. It compares the independent serializer to the raw generator, checks actual table reachability and residual equivalence at each interior layer, enumerates free words on small instances, and passes unpinned transition-trace formulas to CaDiCaL on larger samples. It also checks all nonempty row subsets of the inner-product matrix through four coordinates. All random test inputs use a fixed seed. [Test driver](check_scan_stream_permutation.py)

A companion checkpoint treats all three-state pairs promised to have at most one common word. It gives a randomized SAT reduction and an exact limitation on formula-blind deterministic isolation. [Unique witnesses and the isolation gap](PNPScanUniqueIsolation.md)

The promise studied in the present file has a unique accepted word on every yes input. A proof for the general target still has to exclude every polynomial-time deterministic decider for some NP language. Here the exact linear-time algorithm explicitly prevents obtaining that conclusion on this family.
