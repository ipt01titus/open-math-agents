# Quadratic head travel for deciding joint acceptance of two three-state scans

Research checkpoint for `ComplexityTheory.P_ne_NP` on 5 December 2026. A scan reads every coordinate of one unknown Boolean word exactly once in an explicitly specified order. The decision input is the two scan descriptions. This continues the [parity-tree checkpoint](PNPScanLinearization.md), where merging continuations removed an exponential tree-size cost. Here the main lower bound measures steps of an actual machine and permits arbitrary merging, repeated reads and writes. The restrictions on the machine matter for the conclusion. [Problem](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP)

| Computation on the same permutation promise, description length $N$ bits | Worst-case cost |
| --- | --- |
| Deterministic one-head, one-tape machine, with the input on its work tape | $\Theta(N^2)$ |
| Nondeterministic one-head, one-tape machine accepting inequality | $O(N\log N)$ time on every branch |
| Nondeterministic one-head, one-tape machine accepting equality | $\Omega(N^2)$ even for the length of the fastest accepting branch on some equal inputs |
| Deterministic machine with a separate work tape and independently moving heads | $O(N)$ time |

The deterministic lower bound applies to any machine of the first kind deciding the full scan language. The upper bounds in the table are for the promise. In particular these results supply no superpolynomial deterministic lower bound and do not resolve P versus NP.

## 1. Permutation inequality written into row addresses

Let $p,q$ range over the $m!$ permutations of $m\ge1$ labels. Extend each to $2m$ labels by fixing the second half pointwise. Write the unknown word as two $2m$-bit vectors $x,y$. Scanner A reads consecutive pairs $x_i,y_{p(i)}$ in increasing $i$ and accepts when all pairs agree. Scanner B reads $x_i,y_{q(i)}$ and accepts when at least one pair disagrees. Each coordinate occurs exactly once in each scanner. Two live states remember the first bit and a third state records a failure permanently. On a correct pair reset to the first live state. Complement the result of the very last transition in B. Both scanners then have initial state zero and sole accepting state zero. [Row generator](scan_permutation_text.py)

There is a common accepted word exactly when $p\ne q$. For $p=q$ the final conditions contradict one another. Otherwise choose $i$ with $p(i)\ne q(i)$, set $y$ to the indicator of $p(i)$ and let $x_j=y_{p(j)}$. A succeeds everywhere and B fails its equality check at $i$, as required by its complemented final verdict. [Lean equivalence](PNPScanPermutationText.lean)

Use the [previously fixed bit format](scan_local_sat.py). For $M=4m$ rows per table and $w=\lfloor\log_2 M\rfloor+1$, the header contains $1^w0$ followed by the $w$-bit row count. The two tables follow back to back. Each row contains a $w$-bit address and twelve bits encoding its six transition outputs. Thus
$$N=2w+1+8m(w+12).$$
The last $2m$ rows of A check the fixed-point pairs and are identical on every input of this length. At each of $C=2m(w+12)$ consecutive cell boundaries in that section, the entire variable part of A lies on the left and the entire variable part of B lies on the right. Joining the left half of a diagonal input $(p,p)$ to the right half of $(q,q)$ gives exactly the mixed input $(p,q)$, including all headers, row addresses, transition fields and final conventions. All these inputs are well formed.

## 2. A lower bound on actual travel, including repeated reads and arbitrary rewrites

Fix a one-tape machine with one sequential head, unit moves and finite control $Q$, starting at the left of the input. Its tape extends beyond the input and may be rewritten. Fix one of the $C$ boundaries. During a visit to one half, the machine uses that half's current contents, head position and finite control. Leaving that half changes the side of the head and carries a control state to the other half. The old tape contents on both sides persist. The $Q$-valued list of crossing states determines how to interleave complete visits even if there were arbitrarily many local steps in a visit. [Tape geometry and steps](PNPScanTapeBoundary.lean) · [Local visits and splicing](PNPScanHalfVisits.lean)

For each diagonal $(p,p)$ take its rejecting run. Two distinct diagonals cannot have the same crossing list at this boundary. Otherwise interleave the left visits from the first diagonal with the right visits from the second. Both start on the left, the crossing states and their order agree, and the final side agrees. This constructs a rejecting run on $(p,q)$, which should accept. The same proof allows nondeterministic local moves if the existence of the selected halting verdict certifies equality. In that case select a shortest such run on each diagonal.

**One input across many cuts.** Put $K=m!$. At most $(|Q|+1)^t$ diagonals can have fewer than $t$ crossings at a specified boundary. Pad the short injective lists with an extra symbol to length $t$. Across all $C$ boundaries the number of diagonals that are short somewhere is at most $C(|Q|+1)^t$. For example take $t=\lfloor\log_{|Q|+1}(K)/2\rfloor$. The bad fraction is at most $C/\sqrt K$, tending to zero. Every remaining diagonal incurs at least $Ct$ crossings. Each physical step crosses at most one chosen boundary. Since $C=\Theta(N)$ and $\log K=\Theta(N)$, almost all diagonals in this distribution take $\Omega(N^2)$ steps for any fixed machine. This is the classical crossing-sequence argument applied to the row-address encoding. [Formal count and simultaneous choice](PNPScanCrossings.lean) · [Crossing sequences for one-tape machines, Yale notes](https://www.cs.yale.edu/homes/aspnes/classes/468/notes-2017.pdf)

**A quantitative kernel-checked bound.** Take $k\ge16$, $m=2\cdot2^k$, and let $d\ge1$ satisfy $|Q|+1\le2^d$ and $4d\le k2^k$. For this precise serialization Lean gives a permutation on whose diagonal
$$N^2\le1600d\sum_c|\operatorname{transcript}_c|\le1600d\cdot\text{steps}.$$
The constant is conservative. The proof bounds the factorial below by $2^{k2^k}$, counts the long transcripts at each cut, then chooses a diagonal maximizing the sum. This version also allows the size of the crossing alphabet to vary. If an auxiliary store has at most $2^s$ distinguishable configurations including its control-relevant positions, it adds at most $s$ bits to a crossing message. This yields an $\Omega(N^2/(s+1))$ head-travel bound in the range $s+1$ at most a sufficiently small constant times $N$, with the finite-control contribution absorbed in the constant. More generally, if the head crosses a fixed central cut at most $h$ times, injectivity gives $m!\le(|Q|+1)^{h+1}$, with the auxiliary store included in $Q$. [Explicit arithmetic and travel theorem](PNPScanQuadraticTravel.lean)

## 3. What makes the same inputs easier

**A second work tape.** Parse the unary width and skip the binary count using $w$ work-tape marks. Copy the two tables as a single string to the work tape. Rewind the work head to the start, moving the input head backwards once for every two work-head moves. Its position is now exactly the beginning of B. Compare the copy of A and the original B in one forward sweep. The final twelve bits of B contain the fixed verdict swap and are excluded, e.g. by delaying the mismatch flag by twelve steps. The other fields are identical exactly on the diagonal. This uses $O(N)$ time. Simulating a fixed linear-time two-tape machine by the usual track-and-sweep representation on a single tape takes $O(N^2)$, giving the matching upper bound on this promise.

**Guessing one disagreement on a single tape.** A nondeterministic branch marks the end of the header, the split between the tables, and one cell in each table. Require distinct bits and at least twelve subsequent cells before each table ends. Verify three equalities of distances: the unary width versus the binary count-field length, the two complete table lengths, and the two offsets to the selected cells. Guesses have to respect their order and the actual unary delimiter. Each comparison uses repeated whole-tape sweeps, recording the parity of the active cells in the two intervals and retaining every second one for the next sweep. Reject unequal parities. After at most $1+\lfloor\log_2 N\rfloor$ rounds there is nothing left. All tracks have a fixed alphabet and a constant number of control bits. Every branch halts within $O(N\log N)$ moves. An accepting branch exists exactly when a real differing bit occurs in corresponding positions before the final maps. [Lean verification of halving](PNPScanMarkedOffsets.lean) · [Executable mark verifier](scan_permutation_text.py)

This gives a deterministic versus nondeterministic time separation on the promised inputs for this tape model. Both time bounds are polynomial. The promise also has the linear deterministic two-tape algorithm just described.

## 4. A separate lower bound which survives merging query paths

For every simple graph $G=(V,E)$ without isolated vertices construct $2|E|$ word coordinates, one for each end of an edge. A checks the OR of the two incidence bits per edge, resetting on success. B checks per vertex that all its incidences have the same bit, and allows bit one only if the corresponding input parameter $p_v$ is one. On B's first occurrence of that vertex, seeing one in the reset state goes to state zero when allowed and state two otherwise. Those codes are 00 and 10. Consequently exactly **one physical bit of the scanner description** changes with $p_v$, and distinct parameters change distinct bits. An equal group of degree one resets in the same row. The word with incidence bits $p_v$ works exactly when every edge has an allowed endpoint. Conversely every accepted word selects a cover among the allowed vertices. [Raw generator](scan_read_overlap.py) · [Lean group and cover relations](PNPScanReadCaps.lean)

Bova, Capelli, Mengel and Slivovsky prove that for some degree-three expander graphs on $n$ vertices this monotone graph CNF requires $2^{\Omega(n)}$ size in decomposable negation normal form (DNNF). Fixing physical constants and renaming or complementing the one varying bit per vertex preserves decomposability. The published lower bound therefore applies to the actual scanner decision descriptions. It includes free read-once query DAGs with arbitrary merges and path-dependent query orders. At a query for $v$ both successor subprograms omit $v$, so the two guarded conjunctions in its disjunction are decomposable. The input length is $O(n\log n)$. The strong exponential DNNF theorem is an external input. [Theorem 5 and its cubic graphs](https://arxiv.org/abs/1411.1995)

**Quantifying reuse.** In a deterministic acyclic query program of size $S$, define $P(u)$ as the union of bits queried strictly before $u$ on paths from the root, and $F(u)$ as those queried on paths from $u$ onwards. Write $b=\max_u |P(u)\cap F(u)|$. Cache the values of this intersection on entry to each node. A test of a cached bit becomes a jump. Otherwise the bit is fresh. On an edge keep the old values still needed at the child, including the value just queried when appropriate. Prefetch the remaining new cache entries. Each such entry was absent from the parent's past because it belongs to the child's future, which is contained in the parent's future. Once a bit leaves the future it cannot reappear along that path. These facts give syntactic read-once on the entire refined DAG.

There are at most $2^b$ tests per original node. For each of its two outgoing edges, merge equal retained assignments before fetching the new bits in a fixed order. Across all retained assignments, the resulting binary forest has at most $2^b$ internal nodes on that edge. Thus $O(S2^b)$ nodes suffice. Refinement preserves every verdict because all cached values are the actual input bits. The cubic hard family forces $\log_2(S+1)+b=\Omega(n)$, after specializing the fixed description fields. For polynomial-size programs the past/future intersection must be linear somewhere. This is a union over graph paths and does not measure work memory or the number of actual rereads on a single execution.

**Two reads suffice on the same graphs.** Every graph of maximum degree four splits into two systems of disjoint paths and cycles. Add a second copy, and add $4-\deg(v)$ parallel links between each vertex and its copy. Each connected component is now four-regular and has an even number of edges. Alternating colors around an Euler tour gives precisely two edges of each color at every vertex. Restrict to the original graph. For each color, check the edge constraints along each component in order, remembering the previous bit and the first bit when closing a cycle. Every bit is queried at most once per color and the two traversals have $O(n)$ program size. The orders may differ between the traversals. A linear-size shared program can accordingly have large syntactic overlap using only a constant number of data flags. [DAG refiner, two-color decomposition and two-read program](scan_read_overlap.py)

## Reproduction and scope of verification

The seven Lean modules use Lean 4.33.1 with the project's pinned Mathlib. They establish the permutation equivalence, single-step tape geometry and compression into visits, splicing, counting and simultaneous choice, the explicit quadratic travel estimate from injective cut transcripts, the halving criterion, and the capped-incidence relation and cache freshness. The row-byte compiler, whole-machine tape parsing, asymptotic upper bounds, DNNF transfer, and full DAG-refinement construction are given as mathematical arguments and executable reference checks. The Lean files do not declare a solution to the root problem.

From the pinned Lake project, copy the seven modules into a writable directory and export its absolute path as `RESEARCH`. Run the following in that project.

```sh
lake env bash -c '
  set -eu
  export LEAN_PATH="$RESEARCH:$LEAN_PATH"
  mods="PNPScanPermutationText PNPScanCrossings PNPScanHalfVisits PNPScanTapeBoundary PNPScanQuadraticTravel PNPScanMarkedOffsets PNPScanReadCaps"
  for m in $mods; do
    lean -t0 --root="$RESEARCH" -o "$RESEARCH/$m.olean" "$RESEARCH/$m.lean"
  done
  leanchecker -v $mods
'
```

Run `python3 check_scan_read_again.py --cadical /path/to/cadical` in the research directory. It uses the earlier independent full-trace encoder and leaves the existential word and all intermediate states unpinned.

| Verification | Result |
| --- | --- |
| Raw permutation pairs, all ordered pairs at sizes 1 through 4 | 617 instances, 584 SAT and 33 UNSAT |
| Exact raw string obtained by splicing diagonal inputs at an interior boundary | 82,078 comparisons |
| One-head finite-control simulation on a geometry-marked track | 66 runs, different rejecting transcripts for every diagonal at every tested cut |
| Exhaustive distance-halving checks | 4,225 pairs of lengths |
| Capped graph descriptions through four vertices | 76 labeled graphs, 1,099 raw inputs checked with CaDiCaL |
| General query-DAG refinements | 810 DAGs, all 91,980 verdicts agree, and a graph check verifies syntactic read-once |
