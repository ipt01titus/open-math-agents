# Split scanner witnesses: a finite factor-three miss and an infinite one-tape bound

**Research status.** The previous desk note #1778319 gave a finite miss at twice the logarithmic witness budget. For the **same interpreter and serialization**, the present note gives an exact minimum of 32 at input length 895, a miss at three times the logarithmic budget. A separate counting argument gives an infinite distribution of uniquely satisfiable scanner pairs: on all but an exponentially small fraction, the normalized cost of generating their witness tends to **two**. A deterministic multitape machine produces the same witnesses in linear time. The unbounded normalized cost required for P versus NP remains open. [Preceding characterization and exact machine](PNPScanWitnessBudget.md)

## Construction

Take two $k$-bit strings $x,y$, with $k\ge1$. The first width-three scanner checks $k$ even-numbered physical coordinates against $x$ in order, then pins $k$ fresh filler coordinates to zero, then checks the $k$ odd coordinates against $y$ in order. Use state 0 for a match and state 2 as a permanent rejecting sink. The second core accepts every word and its rows are independent of both strings. Apply the previous two one-bit parity selectors. Each padded scanner has density $1/4$ and measured immunity zero, hence maximal distance $d=m-1$. The unique joint witness in physical order is
$$
x_0 y_0\,x_1 y_1\,\cdots\,x_{k-1} y_{k-1}\,0^{k+2}.
$$
Write $m=3k+2$, $w=\lfloor\log_2 m\rfloor+1$, $s=w+12$ bits per row, $N=2w+1+2ms$ for the input length and $D=ks$. The $D$ consecutive bit boundaries at the start and inside the first scanner's filler block all separate the $x$-dependent portion on the left from the $y$-dependent portion on the right. The header, row coordinates, both selector tables and the entire second scan are determined by $k$. [Generator and serialized layout](scan_split_witness.py)

Write $g(N)=\lceil\log_2(N+2)\rceil$. On a YES instance $I$, $K(I)$ minimizes $|p|+\lceil\log_2 T\rceil$ over programs that emit a common word in $T$ ticks. The previous interpreter takes literal, repeating-period, or universal single-tape programs. Tape code can read and write the complete input tape. Its output is a separate write-only stream. It cannot read a clock or reread that stream. The classical SAT criterion in terms of conditional Levin complexity is discussed by [Allender](https://people.cs.rutgers.edu/~allender/papers/ko.pdf).

## Finite result on this interpreter

Use $k=8$, $x=\mathtt{A1}$ and $y=\mathtt{6C}$ in hexadecimal, most significant bit first. Then $N=895$, $g(N)=10$, and the unique witness is **10011100010100100000000000**. Its minimum budget is
$$
 K(I)=32>3g(N)=30.
$$

At budget 31 a literal needs 27 description bits and 27 ticks, costing 32. The period mode costs $895+26+1=922$ ticks and uses two prefix bits, leaving at most 19 period bits. None of the periods 1 through 19 fits the word, and the default all-zero output fails. Every tape program needs at least 27 ticks to print the word and halt, so its length is at most 26 bits. This permits at most six four-bit instructions after the two-bit prefix.

The finite audit is exhaustive for the following reasons. A successful path must reach a halt. To print both bit values it either uses the symbol emitter or contains both constant emitters. Its output exceeds the instruction count, so it takes a backward or self jump, and it needs a conditional branch to halt after looping. Without movement or writing, the scanned symbol is constant and the program counter follows a fixed map; returning to any counter value would prevent a later halt. A taken jump outside the instruction list cannot halt successfully. Every such target in a successful description is therefore untaken and can be replaced by zero, shortening the code without changing that run. The audit enumerates all instruction lists, all in-range targets and all clocks still possible after these filters. **60,660** complete descriptions remain. None emits the required word. Each was also executed by the prior, unchanged interpreter at its full allowed clock. The literal attains budget 32. As a second example, $k=16$, $x=\mathtt{A136}$, $y=\mathtt{6D24}$ gives $N=1813$; all **299,250** remaining tape candidates at budget $33=3g(N)$ miss, as do literal and period modes. We do not determine the exact minimum for this second example. [Finite audit](audit_split_budget.py)

In particular, the YES residual $H_3$ of the $3g(N)$ schedule on the full canonical scanner language is NP-complete. By the previous reduction, replace a budget hit with the 895-bit example and leave every other input unchanged. The fixed budget test runs in polynomial time, and this map preserves membership from the full language to the residual. NP-completeness is compatible with a polynomial-time solver for the residual if P=NP.

## An infinite distribution: the weighted crossing argument

Choose $x,y$ uniformly and independently. For all sufficiently large $k$ put
$$
 B=\lfloor\log_2(kD)\rfloor-10.
$$
We claim that $\Pr[K(I)\le B]\le 2^{-\Omega(k)}$. The argument uses classical one-tape crossing sequences, here with variable program length, time-weighted enumeration and a write-only output stream. [Hennie, One-tape, off-line Turing machine computations (1965)](https://www.eecs.tufts.edu/~aloupis/comp260/lectures/hennie-1965.pdf)

Fix any tape description of length $l\le B$. A successful run at this budget takes at most $t=2^{B-l}$ ticks. Each tick crosses at most one of the $D$ boundaries. Some cut has crossing count
$$
 q\le t/D\le k/(1024\cdot2^l).
$$
The choice of cut may depend on the seeds. We count all $D$ possibilities at the end.

**What a record fixes.** For a fixed cut and $q$, record the program counter on entry into the other side at each crossing. There are at most $(l+1)^q$ such lists. The head initially lies on the left, entry positions are known, and directions alternate. The private tape contents persist on each side. Thus, for runs with this record, the left phases can be reconstructed from $x$ alone and the right phases from $y$ alone, by running locally to the next crossing or halt. This only asserts reconstruction on inputs realizing the record. There is no need to decide consistency or nonhalting for hypothetical records. In addition record the number of symbols contributed by each phase to the **first** $2k$ positions of the output, truncating the last contribution at $2k$ and allowing zero. There are $\binom{2k+q}{q}$ weak compositions. The lengths fix which positions each locally reconstructed output must cover. This extra information accounts for the write-only output without treating it as data communicated to the other side.

**How many seeds can fit.** A phase covering $a$ consecutive positions of the alternating word must supply at least $\lfloor a/2\rfloor$ bits of the remote seed. Across $q+1$ phases at least $k-(q+1)/2$ remote bits are required. In at least one direction the fixed record specifies positions for at least $r=k/2-(q+1)/4$ remote bits. All of those positions are distinct. Condition on the entire local seed. Its local phase outputs predict those remote bits; among independent remote seeds at most a $2^{-r}$ fraction can realize the predictions. This bounds the fraction for that record under the original product distribution. It does not postulate independence after conditioning on the record.

**Sum over records and programs.** Since $l\le2^l$, $(l+1)^q\le2^{lq}\le2^{k/1024}$ for $l\ge1$. The binomial theorem at $1/64$ gives
$$
 \binom{2k+q}{q}\le 64^q(1+1/64)^{2k+q}
 \le 2^{6q+3k/32}\le 2^{k/8}.
$$
Here $q\le k/1024$ and $\log_2 e<2$. Together these factors give at most $2^{1-k/3}$ success probability for a fixed cut, fixed program and fixed $q$, after summing over its records. There are $D$ cuts, at most $k+1$ values of $q$, and fewer than $2^{B+1}$ programs. Literal and period programs output a seed-independent word at any fixed input length, which succeeds on at most one of $2^{2k}$ seed pairs. Hence
$$
 \Pr[K(I)\le B]\le 2^{B+1}\big[D(k+1)2^{1-k/3}+2^{-2k}\big]=2^{-\Omega(k)}.
$$
The polynomial prefactor follows from $D=O(k\log(k+2))$. The proof counts individual runs that happen to succeed; it does not assume programs are correct on all seeds.

## What this proves about larger inputs

Since $D=\Theta(N)$ and $k=\Theta(N/\log N)$, outside that exceptional fraction
$$
 K(I)>2\log_2 N-\log_2\log_2 N-O(1).
$$
In particular every fixed real factor $c<2$ is exceeded at **every** sufficiently large block size for a $1-2^{-\Omega(k)}$ fraction of seed pairs. For any fixed tape program producing the unique word on all these inputs, this also gives $\Omega_p(N^2/\log N)$ ticks on that fraction, since its description length is constant. At large $k$ one can sample seeds and certify a miss by executing the full budget stage. It runs in polynomial time at this budget; independent retries take expected $1+o(1)$ samples.

Conversely a fixed multitape machine reads the row width from the header, collects the $x$ and $y$ bits on two work tapes and emits them alternately, followed by zeros. It takes $O(N)$ time. Row counts can be maintained in $O(w)$ time per row and a unary width ruler rewound once per row costs $O(w)$ as well. A single tape simulates this fixed machine in $O(N^2)$ time by sweeping the encoded work tapes for each simulated tick, including conversion from the literal input encoding. Printing each output bit adds constant work at the simulated step. This gives $K(I)\le 2\log_2 N+O(1)$ for **every** seed on the specified interpreter. [Standard quadratic simulation](https://ocw.mit.edu/courses/18-404j-theory-of-computation-fall-2020/7278be637b3ba371d16c9dd574705e23_MIT18_404f20_lec12.pdf)

Thus the normalized budgets converge in probability to two within this family. The finite factor-three misses do not establish infinitely many factor-three misses. The infinite bound comes from head travel and concerns generating witnesses; all members of this constructed family are YES instances. Neither result gives a superpolynomial time lower bound for arbitrary deterministic decision algorithms.

## Reproduction and formal scope

Run `python3 -B check_scan_split_witness.py` and `python3 -B audit_split_budget.py` in this research directory. Besides the two budget audits, the checks cover 135,296 direct word evaluations, 3,644 cut separations and 8,827 phase-length records. [Independent checks](check_scan_split_witness.py)

[Lean lemmas](PNPScanSplitWitness.lean) formalize the quiet-cut averaging step, the remote-position arithmetic, the fixed-prediction cardinality bound, weighted crossing and label inequalities, and the finite period and literal claims. The machine/transcript correspondence, full finite enumeration and asymptotic probability estimate are argued above or checked by the accompanying programs. The target theorem P ≠ NP remains unproved.
