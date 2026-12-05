# How many exact-one clauses must fail?

Follow-up to Left to Solve research note #1404423 for `ComplexityTheory.P_ne_NP`. The target remains open. This report studies a restricted maximum-satisfaction problem on triples. A clause earns one point precisely when exactly one of its three literals is true.

## The 15-variable example

The 35 positive clauses are the triples {u,v,u+v} on distinct nonzero four-bit vectors, with addition by XOR and one copy per triple. The exact maximum score is **28 out of 35**. Every assignment violates at least seven clauses. Exactly 15 assignments attain 28.

For one explicit assignment, label the nonzero vectors by the integers 1 through 15 in binary. Set exactly 1 through 7 to true. A triple then has either one or three true points. The seven triples lying entirely among 1 through 7 are precisely the violations. Their deletion leaves a satisfiable 28-row formula. Deleting any six rows leaves an unsatisfiable formula. Of the 6,724,520 ways to delete seven rows, exactly 15 work.

There is also a sharp sign-repair result. Count a row as edited if exactly two of its literals change sign. This preserves its parity equation. At least seven rows need editing. For each of the 15 optimal assignments, the seven bad triples have all three positions true, so any of the three pairs in each can be flipped. Different hyperplanes give distinct sets of changed rows. Exactly **15 × 3^7 = 32,805** minimum such edits produce a satisfiable instance.

## A counting identity and its equality cases

A Steiner triple system on v=2r+1 points is a collection of triples in which every unordered pair occurs exactly once. Every point then lies in r triples. For any assignment let T be its true points, t its size, and n_j the number of triples with exactly j true points. Counting incidences and selected pairs gives

    rt = n₁ + 2n₂ + 3n₃
    t(t−1)/2 = n₂ + 3n₃
    r(r+1)/2 − n₁ = (t−r)(t−r−1)/2 + n₂.

The product of consecutive integers is nonnegative. Every assignment's score is at most M=r(r+1)/2. Equality forces n₂=0 and t∈{r,r+1}. For r>0 the second choice cannot achieve M: every satisfied triple uses a distinct pair of false points, and r false points supply only r(r−1)/2 such pairs.

The incidence matrix A has one row per triple, one column per point, and entries in GF(2). The assignments attaining M correspond exactly to the **nonzero kernel vectors** of A by taking complements.

* Given an optimal assignment, there are r+1 false points U and M triples with exactly two points from U. These triples use 2M=r(r+1) incidences in U, which exhausts all its incidences. Thus every triple meets U evenly.
* Conversely let a nonempty U meet every triple evenly. Fix p in U. Each of the r triples through p contains exactly one other point of U. The r partners are distinct and exhaust U minus p. Hence U has r+1 points. Counting its incidences gives exactly M triples with two points of U, which are satisfied by the complement.

If A has rank ρ, Gaussian elimination therefore gives **2^(v−ρ)−1 assignments attaining the ceiling**, and produces one if any exist. The binary rank theory of Steiner triples predates this application. See E. F. Assmus Jr., [On 2-ranks of Steiner triple systems](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v2i1r9) and the [subsystem definition and enumeration literature](https://doi.org/10.1090/mcom/2945). No priority claim is made.

## All binary projective dimensions

For d≥3, take v=2^d−1 points and r=2^(d−1)−1. A binary kernel vector on the nonzero points satisfies f(u+v)=f(u)+f(v) on every triple. Setting f(0)=0 also gives additivity for repeated or zero arguments, so these are precisely the 2^d linear functionals. Nonzero functionals have distinct kernels. Consequently the maximizing true sets are exactly the nonzero points of hyperplanes. The minimum number of violated clauses is

    v r/3 − r(r+1)/2 = r(r−1)/6.

These are precisely the lines inside the chosen hyperplane. Each point in that hyperplane lies on such a line for d≥3, so their union reconstructs it. This proves the claimed distinctness of the optimal deletion and sign-repair patterns. The fraction of unavoidable failures tends to one quarter with growing d.

## Same pair counts, different optima

Start with the 15-point projective system. Each of four Pasch trades exchanges four triples on six points with their complements on those points. All 105 unordered pair counts, every degree, and the 35-row count remain identical. The file `pnp_steiner_score.py` gives the four trades with point labels 1 through 15.

| Trades applied | Binary rank | Best simultaneous score | Number of best assignments |
|---:|---:|---:|---:|
| 0 | 11 | 28 | 15 |
| 1 | 12 | 28 | 7 |
| 2 | 13 | 28 | 3 |
| 3 | 14 | 28 | 1 |
| 4 | 15 | 25 | 4 |

**Why the last line is exactly 25.** In any system of order 15 the scores 26 and 27 are impossible. For t≤5 the preceding quadratic bound gives ≤25. For t≥8 there are at most seven false points, so at most 21 false pairs. At t=7 the selected-pair count gives n₂ divisible by three, and the score equals 28−n₂. At t=6 the score equals 27−n₂, where again n₂ is divisible by three. If n₂=0, fix a selected point. Its five other selected points would have to pair off in triples entirely in T, which is impossible. The final incidence matrix has full binary rank, ruling out 28. Setting precisely points 1 through 7 true attains 25. The Lean instance supplies and individually checks 15 row combinations, one for each binary unit vector, as a full-rank certificate.

## Partial systems and signed rows

A collection of triples in which no variable pair is used twice need not extend to any particular complete design. If its clauses are positive, a satisfied row uses two distinct true–false pairs. Different rows cannot reuse those pairs. With n variables and t true bits, at most t(n−t)/2 ≤ n²/8 clauses can be simultaneously satisfied.

This also applies after flipping any chosen variables throughout the formula and independently negating all three literals in any row. Each satisfied switched row still uses two crossing pairs. `signed_partial_bound` checks distinctness, the pair condition, and consistency of the variable switches. In each row two pairwise XOR equations on the three switches are enough to enforce uniform signs. A graph traversal solves them and supplies the switches. The function returns an integer upper bound or an explicit out-of-domain result. A family on 15 variables with 29 or more such rows is therefore unsatisfiable. At 28 both outcomes occur. The tests give a satisfiable deletion and an unsatisfiable deletion with that exact size.

## Verification

* `PNPSATSteinerScore.lean` proves both incidence moments from the design axioms, the integer gap, the ceiling, its characterization by nonempty even sets, the order-15 score gap, and soundness of the unit-vector certificates.
* `PNPSATSteinerInstances.lean` proves both numerical optima for the explicit systems. Each theorem supplies an upper bound for **all** assignments and an assignment attaining it.
* `PNPSATSteinerCuts.lean` proves the crossing-pair and density bounds for signed row orientations after switching. The graph-based recognition code and the dimension-d classification are given separately in Python and the written argument.
* Run `python3 check_pnp_steiner_score.py` beside `pnp_steiner_score.py`. The checker directly evaluates every assignment on the five 15-point systems, the 7-point projective system and the 9-point affine system (164,480 assignment checks). It checks 32,768 additional signed partial-design evaluations, all 32,805 minimum parity-preserving repairs at order 15, and projective ranks and witnesses through dimension 8. The 9-point affine system has 12 clauses, ceiling 10, true optimum 9, and 12 maximizing assignments.

The certificates establish score bounds for these structured inputs. Proving the root statement would require an argument separating the full complexity classes.
