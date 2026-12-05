# Can every deterministic solver for two width-three scans be slow?

No unconditional superpolynomial time bound for unrestricted deterministic algorithms was obtained. This checkpoint tests a proposed proof via the number of possible states. It gives an all-orders lower bound for explicit representations, a direct algorithm which escapes it, a decision communication bound, and an ETH-conditional time bound against all algorithms.

The input consists of two explicitly tabulated deterministic scans of one Boolean word. Each reads each of its m coordinates exactly once, in a preset order of its own. Each layer has at most three states. The question is whether some word is accepted by both. The earlier [report and CNF reduction](./PNPClockCertificates.md) shows that the decision language is NP-complete. A polynomial-time decision algorithm for it would imply P = NP, and P = NP would supply such an algorithm.

## Fixed orders can all be hard for the same pair

Let the vertices of a square grid of side 4k be Boolean variables. A legal word assigns 1 to at least one endpoint of every edge. One scan checks all horizontal edges in row order, the other all vertical edges in column order. Each uses three states: the last bit was 1, the last bit was 0, or a violation has already occurred. The first transition of a new row or column ignores the previous nonfailure state. The tables have O(N) entries for N = 16k² vertices.

**Theorem.** Fix any subset S of exactly half the vertices. Suppose a deterministic summary of the assignment on S must, together with every suffix assignment, determine whether the full word is legal. The summary attains at least 2^k distinct states. This holds for every balanced cut, hence for every fixed order including one chosen after reading both programs. The Lean theorem is [every_balanced_cut](./PNPScanEveryOrder.lean).

To see why, color the prefix and suffix differently. If at least 2k rows are mixed, at least k mixed rows have the same row parity. Otherwise there must be both a row entirely in the prefix and a row entirely in the suffix: without one of these, all cells of one color would fit in fewer than 2k rows. Every column is then mixed and we can use equally spaced columns. In each selected line choose an adjacent pair of cells with opposite colors. The selected lines are nonconsecutive. Write the prefix endpoints as aᵢ and the suffix endpoints as bᵢ. The aᵢ are pairwise nonadjacent, and aᵢ is adjacent to bⱼ precisely when i = j.

Set any subset of the aᵢ to zero and every other prefix bit to one. In the suffix leave just bⱼ at zero. The resulting word is legal precisely when aⱼ was one. Each different subset of the aᵢ thus needs a different summary. In an explicitly layered deterministic decision diagram this gives at least 2^(√N/4) states across that cut. For algorithms storing the state implicitly the information bound is k **bits**. An implicit representation of 2^k possibilities need not enumerate them.

**Direct decision with arbitrary partial inputs.** Fill every unspecified grid bit with one. This extension succeeds exactly when no edge joins two prescribed zeros. One pass over the vertices and edges decides in O(N) time, including instances with no extension. The proof is [extend_pins](./PNPScanCutWitness.lean). Thus even a compiler that examines the program code to choose the best fixed word order can face a superpolynomial diagram, on a family with a linear-time extension test.

A numerical cross-check counts distinguishable residual functions at *every* cut. For a prefix S and independent prefix zeros Z, the residual on the suffix requires an independent zero set avoiding the suffix neighbors of Z. Different suffix neighborhoods are distinguished by a singleton suffix zero. All nonindependent Z give one additional constant-false residual. Dynamic programming over prefix subsets minimizes the maximum residual count over all orders. Constant residuals are included. Direct suffix truth tables and literal enumeration of all permutations also verify every grid with at most nine cells in this table.

| Grid | Minimum peak number of residuals over all orders | Prefix subsets |
| --- | ---: | ---: |
| 2 by 2 | 3 | 16 |
| 2 by 3 | 4 | 64 |
| 2 by 4 | 4 | 256 |
| 3 by 3 | 6 | 512 |
| 3 by 4 | 6 | 4,096 |
| 3 by 5 | 6 | 32,768 |
| 4 by 4 | 9 | 65,536 |

The broader connection between graph width and compilation lower bounds is known. In particular, bounded-degree, bounded-arity monotone CNFs have DNNF size exponential in their treewidth. That result applies to this grid family as well. See [Amarilli, Capelli, Monet and Senellart](https://arxiv.org/abs/1811.02944).

## Recognizing when local decision is enough, directly from the code

An algorithm given unlabeled transition tables need not be told that it has received graph constraints. A polynomial test recognizes a larger tractable family. For each scan separately, check whether three accepted words always have an accepted coordinatewise majority. Simulate four copies of the scan in its own order. At each position choose three bits, feed their majority to the fourth copy, and propagate the reachable quadruples. Closure fails exactly when the three chosen runs can accept while the fourth rejects. At width w this takes O((m+1)w⁴) table operations.

A nonempty majority-closed Boolean relation is determined by the projections onto its single variables and pairs. The [Lean proof](./PNPScanMajority.lean) works by induction on a list of positions. For a list of length at least three, construct three witnesses, each missing one of its first three positions. Their majority fits all positions. Existence of a word is handled separately, including the zero-variable case. The characterization of bijunctive relations is classical. See [Gopalan, Kolaitis, Maneva and Papadimitriou](https://users.soe.ucsc.edu/~kolaitis/bio11/papers11/siamjc09.pdf).

For each scan, test every forbidden assignment on at most two coordinates by ordinary reachability with the chosen bits pinned. Each forbidden tuple yields one unit or binary clause. If both scans pass the closure test, the union of their clauses is a 2-SAT instance with exactly the jointly accepted words, for arbitrary scan orders. Enumerating all projections takes O((m+1)³w) table operations per scan. The implementation uses a simple implication-graph reachability test with O((m+1)³) time; the final 2-SAT stage also admits a linear-time SCC algorithm in the size of the clause list.

This property has a sharp limitation for the previous reduction. The variable-copy equality scan is always majority-closed. A disjoint three-literal clause on occurrence bits already fails closure: three words can satisfy the clause through different literals but their majority falsifies it. Other disjoint clause blocks can be kept identically satisfied. Joint acceptance is NP-complete even with the promise that the designated equality scan is majority-closed.

## A decision lower bound on the actual pair of programs

Give one program description to Alice and the other to Bob. For a subset A of the m positions, make the first width-three scan accept words that mark exactly one position and mark it in A. The three states are no mark yet, one permitted mark, and failure. Bob does the same for B. Nonemptiness is equivalent to A intersecting B.

In any deterministic two-party protocol with labeled leaves, the inputs reaching a leaf form a rectangle. All 2^m inputs (A, complement A) reject. If two different diagonal inputs shared a leaf, both crossed pairs would have to reject, forcing simultaneously A ⊆ B and B ⊆ A. Thus there are at least 2^m leaves and worst-case communication is at least m bits. [bit_cost](./PNPScanInstanceCommunication.lean) checks the finite rectangle-counting argument. Arbitrary local computation and interaction are allowed. A two-segment streaming solver with p passes and s bits of persistent state induces such a protocol using at most (2p−1)s+1 communicated bits, including the output. This obstruction also has a ceiling: communicating an entire explicitly encoded scan always suffices. It does not impose a superpolynomial time bound on a central algorithm.

## What can be said about all deterministic algorithms

Assume the **Exponential Time Hypothesis** in its standard positive-exponent form for 3-SAT. Then no deterministic algorithm decides these width-three pairs in time 2^o(m) times a polynomial in the explicit encoding length. By sparsification, for each fixed ε > 0 an n-variable 3-CNF can be split into at most 2^(ε n) instances with Oε(n) clauses. The earlier scanner construction produces one bit per literal occurrence, so m = Oε(n) on each. A hypothetical subexponential scanner solver would give a 3-SAT algorithm with exponential constant as small as desired, contradicting ETH. No lower bound is assumed for the scanner itself. The unproved premise is ETH. See [Impagliazzo, Paturi and Zane](https://doi.org/10.1006/jcss.2001.1774).

The unconditional separation for general algorithms still needs a lower bound for deciding nonemptiness from the two descriptions. The grid family explicitly refutes a transfer based solely on the size of a diagram for evaluating all words. The communication argument applies to the decision inputs but gives only a linear bit bound.

## Reproducing the checks

- The five Lean modules in this checkpoint import Mathlib or one of the adjacent modules. Compile PNPScanGridBalance and PNPScanCutWitness before PNPScanEveryOrder. All five modules were replayed with leanchecker.
- Build scan_grid_orders.cpp with a C++17 compiler and run the binary to reproduce the grid table.
- Run scan_majority_solver.py next to check_clock_scans.py from the previous checkpoint. The checks cover all 278 Boolean relations of arities zero through three, all 27,832 ordered pairs of majority-closed relations of the same arity on those domains, all 19,683 partial assignments of the 3 by 3 grid, and 1,024 pairs of five-position subset descriptions.
- The Lean artifacts establish the specific counting, separation and reconstruction lemmas. ETH, the complexity consequences of the earlier SAT reduction, and the runtime analyses are the explicit mathematical arguments above. No proof of the Millennium conjecture is claimed.
