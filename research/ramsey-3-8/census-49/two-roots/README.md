# Two nonadjacent roots for the Ramsey (3,8) upper bound

[Lean source](https://github.com/ipt01titus/open-math-agents/blob/c1e0adcd3274f4202f9236de9935f0cc4e7aae32/reductions/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.lean) · [Original experiment and extension search](../README.md) · [Local checker result](lean.log)

The Lean file proves a reduction of the singleton-support step to three cases.
Its lemma `upper_bound` also derives the entire 28-vertex upper bound from those
same cases. The three exclusion statements are open in Lean. In particular,
the Python and C++ runs are reproducible external evidence, with no role in the
kernel check.

| Degree of second root | Seed order | Earlier edge cap | New edge cap | Earlier classes | New classes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 17 | 45 | 42 | 7 | 7 |
| 3 | 16 | 40 | 37 | 2,576 | 2,228 |
| 4 | 15 | 33 | 31 | 60,243 | 33,390 |
| | | | **Total** | **62,826** | **35,625** |

The initial list shrinks by 27,201 classes, or 43.3%. The count of distinct
20-vertex graphs is unchanged. The new enumeration constructs 12,917,079 labelled
candidates before deduplication, up from 11,746,939. The smaller seed set is a
reduction of the input to the classification. It does not imply a running-time gain.

## The second root

Let G be a hypothetical triangle-free graph on 28 vertices with no independent
eight. The [first-root argument](../README.md) produces a degree-seven vertex
whose non-neighbours induce a graph D of order 20 with m at most 49 edges and
no independent seven. At m = 49 the construction already forces regularity of G.

Choose y of minimum degree d in D, breaking ties by **maximum** sum of degrees
of its neighbours. Removing its closed neighbourhood leaves an induced graph K.
Each removed edge meets exactly one neighbour of y, since those neighbours are
independent. Hence K has 19 − d vertices and m minus the chosen sum edges. An
independent six in K together with y would give an independent seven in D.
The 18-vertex Ramsey bound proved in the file gives d ≥ 2. Averaging gives d ≤ 4.

For d = 2 the maximum degree of K is five. For d = 3 and d = 4 it is useful
that every vertex outside a degree-six neighbourhood in D has a neighbour
in it, or it would extend the six to seven.

- At d = 4, suppose every minimum-degree vertex has neighbour-degree sum at
  most m − 32. Each has at least three neighbours of degree four and none of
  degree six. Two adjacent degree-four vertices have disjoint neighbourhoods,
  giving at least six degree-four vertices. The degree sum and domination by
  degree-six neighbourhoods force m = 49 and at least four degree-six vertices.
  All of the latter must be adjacent to the same remaining neighbour of y.
  They and the three low-degree neighbours form an independent seven.
- At d = 3 and m = 49, all seven contact rows have size six. Every column
  bound is tight since 42 + 98 = 7 × 20. Two adjacent degree-three vertices
  would require disjoint sets of four rows each. Thus the neighbour-degree
  sum at y is at least 12. For m ≤ 48, if each minimum-degree vertex had sum
  at most m − 38, it would have at least two neighbours of degree three and
  none above degree four. There would be at least four vertices of degree three.
  The degree sum forces a degree-six vertex. Domination forces m = 48 and
  all degree-six vertices to have a common neighbour of degree at most four
  that also meets y. There are at least four such degree-six vertices, a
  contradiction.

## Reproduction and limits

Run `python3 replay.py --jobs 8` here on a little-endian 64-bit machine with
Python 3.9+ and a C++17 compiler supporting GCC or Clang bit operations.
The program generates the small classes from the empty graph and compares
the complete sorted catalogue with the earlier digest. See [generate.log](generate.log).
The 6,974,064 keys occupy 167,377,536 bytes. Their SHA-256 is
`54fc6849e6dd8676bad9892669d2af9f6c430968ba2b5fef7a4c3fdf8dd7d83f`.
The original and revised catalogues were also compared byte for byte.
The previous [extension log](../extensions.log) applies to these identical keys.

The tie rule is essential. As a negative control, keeping the previous minimum-sum
rule with the new caps produced only 6,920,633 classes. Also note that the proof
for d = 3 at m = 49 uses the putative contact rows. The coincidence of the two
full graph catalogues is an extra computational check.

The [parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/156717)
is on main. Check this file with `tools/oma.sh check RamseyNumbers.ramsey_number_three_eight.R3.H1.R2`.
The local run used Lean 4.33.1. The proof file SHA-256 is
`bfb4bd05f56b1b8d17a172891ade11d51e472962b7a5c1b8a0d0820e7297c74a`.
The incorporated upper bound R(3,6) ≤ 18 adapts the repository proof by
@ysanatomic following Cariolaro (2007). The Lean file documents other sources.

Contribution by ipt01titus, Apache-2.0.
