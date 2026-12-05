# Clock certificates and the width of two scans

Research checkpoint for ComplexityTheory.P_ne_NP. The main conjecture remains open. This note gives a tractable case and a sharp NP-completeness boundary for a restricted model. No claim of priority is made.

## Two small programs reading the same word

Each deterministic scan has an explicit transition table for each of the m input positions. The order is fixed in advance and each scan reads each input bit exactly once. Width counts all states at a layer, including an absorbing rejection state if used. The two scans may have different orders. We ask whether there exists one word accepted by both. Final acceptance is any specified set of states. On the width-two side, an empty or full final set is trivial, and a single accepting state can be relabelled as 1.

| Restrictions | Joint acceptance of some word |
| --- | --- |
| Same order, widths u and w | Product reachability in O((m+1)uw) transition operations |
| Arbitrary orders, one width at most 2, the other width w | O((m+1)²w) transition and state operations |
| Arbitrary orders, both widths at most 3 | NP-complete, even for the two specific kinds of scans below |

Bounds use indexed transition tables and Boolean state arrays in the usual unit-cost RAM model. The mixed-width solver needs O(m+w) working storage beyond its input. Python uses sets for readability. Fixed-width tables give polynomial bit complexity as well.

### Why two states suffice for an algorithm

For each possible last reset of the binary scan, and one additional case for no reset, construct a constraint on each input bit. Fixing the bit in one layer gives a function from two states to two states. A constant function erases the previous state. A nonconstant function preserves or flips it. At the proposed last reset, discard bit values that give a nonconstant function there. After that layer, discard bit values that give a constant function. Earlier layers are unrestricted. For the no-reset case require every selected transition to be nonconstant.

The final binary state is the XOR of unary contributions. Before the reset the contribution is zero. At the reset it is the constant output. On every subsequent layer it is the flip bit, equal to the transition's value at state zero. The base bit is zero if there is a reset and the starting state otherwise. XOR can be accumulated in the other scan's order.

For each of the m+1 cases, process the second scan once. Keep reachable pairs of its current state and the binary parity. Try both allowed values of each fresh bit, update the state and parity, and merge identical pairs. Each reachable pair arises from a consistent assignment to the bits already read, since none of them will be requested again. Every word belongs to exactly one last-reset case and produces its original two outputs. At most 2w pairs occur at a layer. This proves the mixed-width bound for every allowed input size and arbitrary permutations.

### Why three states encode SAT

Use one separate bit for each literal occurrence in a CNF. The first scan reads in clause order. Its three states are failed, still looking for a true literal, and already found one in the current clause. At a clause boundary the precomputed transition either rejects or starts the next clause. An empty clause sets the initial state to failed.

The second scan reads occurrences grouped by the original variable. Its three states are failed, remember 0, and remember 1. Each group's first layer initializes the remembered bit and later layers compare it. Boundaries are known from the transition tables. Singleton groups and the empty formula satisfy these conventions.

A jointly accepted occurrence word assigns the same bit to every copy of a variable and satisfies every clause. Conversely every satisfying assignment to the occurring variables gives exactly one such word. The two explicit tables contain one layer per occurrence each. They can be built in polynomial time, using linear many transitions. Membership in NP follows by supplying the word. With the same order, running both transitions on the same fresh bit at each layer gives the simple product algorithm in the first row.

## Why this started as a diagonalization attempt

List clocked polynomial-time deterministic machines and select distinct test inputs. A language that disagrees with each machine at its test input disagrees with every listed decider. The missing step is to construct such a language with a single polynomial bound on verification. Running each machine up to its own clock gives no common exponent.

Consider a monitor with a k-bit clock. On tick u it raises an alarm precisely when its Boolean guard accepts the k bits for u. It rejects if no alarm ever occurs. For two explicitly encoded scans as guard, emptiness is in P in the mixed-width case above, and is coNP-complete already at width three on both sides. A uniform NP verifier for all rejecting width-three pairs exists exactly if NP = coNP. A polynomial decision algorithm for all these pairs exists exactly if P = NP. The reduction and these consequences are ordinary, unrelativized complexity arguments. They do not prove a lower bound against all algorithms.

### Checking selected ticks

Suppose a verifier sees the guard only through adaptive batches of queried table entries. Fix a witness for an all-zero guard, choose a uniform random seed from a finite set and compare the zero table with each possible single marked entry. Let T be the table size, A the number of seeds accepting zero for the fixed witness, S an upper bound on the number accepting any one marked table with this witness, and K the maximum distinct entries visited on a zero-table accepting run. Then

    T A ≤ T S + A K.

If an accepting run misses a position, the single-mark table there returns the same transcript and is also accepted. Counting marked positions against seeds gives the inequality. A fixed certificate of any length and arbitrary adaptive choices are allowed. The seed is selected independently after the witness is fixed. With at most q batches of at most B entries, K ≤ qB. Perfect completeness and soundness error at most one third require covering at least two thirds of the table in the worst case on accepting zero runs.

For G equal, disjoint blocks of B entries, a uniform cyclic shift of a fixed q-block mask covers each entry on exactly q of the G seeds. It accepts zero always and accepts each singleton with probability 1-q/G. For example, with 1,048,576 entries, 64 per block and perfect completeness, 10,923 block queries are necessary and sufficient for error at most one third. This oracle statement allows access to queried values only. Even a singleton has a short explicit description and code inspection can reveal it immediately.

### Direct inspection of a circuit guard

For decomposable negation normal form, the inputs of every AND gate have disjoint variable sets. Evaluate each literal as satisfiable, handle constants by value, and propagate AND/OR. Disjointness permits satisfying assignments at an AND to be joined. Memoized over the DAG, this takes one pass on a promised decomposable input. This is a known result of knowledge compilation.

Allowing one shared variable at an AND suffices to express every CNF in linear gate count when sharing gates is allowed. Compile a clause backwards as a chain of literal tests. A successful test jumps to the already compiled remaining clauses and a failed test jumps to the remaining literals, ultimately rejecting at the end of the clause. Each test expands to (literal AND yes) OR (opposite literal AND no). Both ANDs have a literal input, and the OR branches are mutually exclusive. There is one shared test node per occurrence, at most five NNF nodes per occurrence and two constants. Terminals also encode the empty CNF and empty clauses.

## Verification and scope

- PNPClockQueries.lean proves diagonal disagreement, adaptive transcript locality, perfect coverage and the finite-seed lower bound.
- PNPClockSampler.lean proves the exact hit and miss counts of translated masks in a finite abelian group.
- PNPClockPrograms.lean proves satisfiability propagation under decomposability and correctness, exact node count and well-formed references of the CNF-to-test-program compiler.
- PNPClockTwoOrders.lean proves the generic shared-bit reachability invariant and the equivalence between a consistent, clause-satisfying occurrence word and an original satisfying assignment.
- PNPClockTwoStates.lean formalizes the two-state transformations, exhaustive symbolic last-reset cases and the invariance of their effects under reordering.
- check_clock_scans.py constructs the actual two three-state transition tables. It checks 467 CNFs and 5,739 occurrence words, including empty clauses, repetitions and different orders.
- check_clock_two_states.py implements the mixed-width algorithm. Brute-force word enumeration independently checks 132,800 binary-scan pairs and 945 additional mixed-width pairs of widths three through nine on the second side.

The asymptotic runtime analysis and the complexity classifications are the mathematical arguments above. The Lean files verify their stated lemmas. They do not formalize a Turing-machine complexity-class separation. Both Python checks run with the standard library from the directory containing the files.

Background: Stephen Cook, [The P versus NP Problem](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf). Adnan Darwiche and Pierre Marquis, [A Knowledge Compilation Map](https://doi.org/10.1613/jair.989). Baker, Gill and Solovay, [Relativizations of the P =? NP Question](https://doi.org/10.1137/0204037). For other read-twice branching-program restrictions see [An Exact Algorithm for Oblivious Read-Twice Branching Program Satisfiability](https://doi.org/10.1587/transfun.E99.A.1019).
