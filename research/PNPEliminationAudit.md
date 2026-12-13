# Which steps of the proposed SAT elimination argument can be closed?

Audit of [pull request 226955](https://github.com/lefttosolve2/open-math-agents/pull/226955), at commit `7fb0817abe1734785cd9e09322aaa9a7afb8f140`. This is a research note on the exact Left to Solve target `ComplexityTheory.P_ne_NP`. It supplies no proof of either class equality or class separation.

## The implication assumed by the candidate

The [submitted proof](https://github.com/kdurepo/open-math-agents/blob/7fb0817abe1734785cd9e09322aaa9a7afb8f140/proofs/ComplexityTheory.P_ne_NP.lean) correctly derives an upper bound $t\le n^7$ from $k\le n^3$, $c\le n^4$, $t\le kc$ and sign conditions. Call the universally quantified arithmetic implication $B$. The step actually used to conclude $P=NP$ requires $B\to(P=NP)$. Since $B$ has already been proved, the required premise is equivalent to $P=NP$ itself. The target file leaves this implication with a Lean placeholder. The project linter, run locally on the unmodified candidate at its required relative path, rejects it with `forbidden: 'sorry'`. [Logical equivalence, theorem `bridgeIff`](PNPProjectionTradeoff.lean)

## What the simulation premise says exactly

The [KoAT adapter in that commit](https://github.com/kdurepo/open-math-agents/blob/7fb0817abe1734785cd9e09322aaa9a7afb8f140/research/KoATMachineBridge.lean) proves an upper bound on the length of every run from its start state. We prove the converse in Lean against the original, unmodified definitions. For all natural $n$ and $l$,
$$
  (\exists v,\; \mathrm{Run}(l,\mathrm{start}(n,0,0,0,0,0,0),v))
       \quad\Longleftrightarrow\quad l\le 3n+2 .
$$
There is one initialization step, followed by $n$ iterations in the bound phase and one transition into the reduce phase. Each of the $n$ reduce iterations takes exactly two steps. The merge counter stays zero, so its decrement loop never runs. Every prefix of this full run is legal, including the empty prefix and the full run at $n=0$. Consequently the adapter premise at $l=M.\mathrm{time}(n)$ says exactly that this supplied clock is at most $3n+2$ on all input lengths. A machine deciding SAT and a proof about its computation or time bound would still have to be provided. [Full-run, prefix and biconditional proofs](PNPKoATExactClock.lean)

## Exact cost of keeping a projected formula in CNF

The candidate's Python example eliminates selectors $z_i$ from one clause requiring at least one $z_i$ and from $(\neg z_i\lor x_i),(\neg z_i\lor y_i)$ for each $i$. Its exact projection onto the $2n$ data bits is
$$
     F_n(x,y)=\bigvee_{i=1}^{n}(x_i\land y_i).
$$
A true pair supplies a suitable selector. Conversely any true selector forces its pair true. A 3-CNF input of linear size is also possible by replacing the long clause with a running OR encoded by gates and fixing its output to true.

**Every equivalent CNF over the data bits requires at least $2^n$ clauses.** This includes arbitrary signed clauses, pivot orders and semantics-preserving simplification. For each of the $2^n$ assignments with exactly one true bit per pair, choose a falsified clause. One clause cannot be chosen at two different such assignments. Their bitwise OR makes a pair true, but every literal false at both assignments stays false at their OR. Conversely, distributing OR over the pairs gives precisely $2^n$ clauses, one for each choice of a bit from each pair. The conclusion concerns algorithms required to output the entire projected Boolean function in CNF. A decision problem that asks only whether some satisfying assignment exists requires less output. [General lower bound and source semantics](PNPProjectionTradeoff.lean)

**With $k$ auxiliary bits and $s$ clauses, $2^n\le s^{2^k}$.** Here the condition is exact existential representation on *every* data assignment. At a maximal false assignment record one failed clause index for each of the $2^k$ possible auxiliary assignments. These lists determine their underlying data assignments uniquely. Otherwise the OR of two distinct data assignments satisfies $F_n$, but for every auxiliary assignment its selected clause would still fail there. This is a direct finite injection and the Lean theorem `clauseBound` proves it for all $n,k,s$, including boundary cases.

For an upper bound partition the $n$ pairs among $q=2^k$ buckets, sizes differing by at most one. The auxiliary assignment selects a bucket. Write its direct CNF and add a guard to each of its clauses disabling that clause in every other bucket. Empty buckets require a guarded empty clause. This uses at most $q\,2^{\lceil n/q\rceil}$ clauses for $q\le n$, with at most $k+\lceil n/q\rceil$ literals per clause. For $q>n$ one may ignore surplus bits or use only $\lceil\log_2 n\rceil$ bits. The two bounds locate the polynomial-size threshold for $n\to\infty$: polynomial-size representations exist with a budget of $k(n)$ bits exactly when $2^{k(n)}=\Omega(n/\log n)$. The bucket sizes and clauses can be constructed explicitly. [Bucket semantics and projection](PNPProjectionTradeoff.lean)

**One auxiliary bit gives an exact small example.** Remove tautologies and duplicate literals. If $u$ clauses omit the bit and $a,b$ clauses contain its positive or negative literal, eliminating it produces at most $u+ab$ clauses. Indeed every opposite-polarity pair contributes at most one resolvent, and the neutral clauses remain. Equivalence follows since a fixed data assignment must either satisfy all residual clauses of one polarity or all of the other. With $s=u+a+b$, this gives
$$
     2^n\le u+ab\le u+(s-u)^2/4\le \max(s,s^2/4).
$$
The last inequality follows from convexity in $u$ and the endpoints $0,s$. For even $n=2r\ge2$ the minimum is exactly $2^{r+1}$. The lower bound above gives this number, and two equal buckets attain it. For eight pairs that means 256 clauses with no auxiliary bit and exactly 32 with one. Both minima apply to arbitrary equivalent existential CNFs of the stated form. The one-bit improvement is a paper proof; the Lean module proves the general injection and bucket semantics.

## Limits for a SAT decision procedure

The linear-size expression $F_n$ itself is easy to evaluate. The example rules out a polynomial clause budget for exact, auxiliary-free projection. A separate, established lower bound addresses decision with unrestricted pivot order *within plain resolution*. A Davis–Putnam refutation of an unsatisfiable input by explicit resolvents gives a resolution proof. Tseitin contradictions on 3-regular expanders have linear input size measured in literal occurrences, but require exponentially many resolution lines in the number of vertices. Even the best pivot order cannot give polynomial total work for this procedure on all inputs. This is a proof-system limitation; in this example summing the parity constraints modulo two already proves a contradiction. [Ben-Sasson and Wigderson, Corollary 4.5, crediting Urquhart](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf) · [Davis–Putnam and resolution](https://www.cs.umd.edu/~gasarch/TOPICS/resolution/resolution.pdf)

## Reproduction

Use the project's pinned formal-conjectures Lake environment. Download only the original `research/KoATMachineBridge.lean` from the commit above into an input directory; its Git blob ID is `63f3f583f1366898a5e42b39523b661d6db0e32e`. Compile that module with Lean and add its directory to `LEAN_PATH`. Compile `PNPKoATExactClock.lean` and `PNPProjectionTradeoff.lean` in the same environment and replay each with `leanchecker`. Both modules were compiled and replayed locally. The first imports the exact candidate model. The second imports only Mathlib.

The [reference generator and finite checks](check_projection_tradeoff.py) validate the existential projection and uniqueness of the failed-clause signatures on 5,460 data assignments across 24 encodings. They also check the claimed clause counts in six even-size examples. Run `python3 -B check_projection_tradeoff.py`.
