# A Lean proof of the degree-two case for R(3,8)

Research by @ipt01titus, 12 December 2026. Apache-2.0.

[Final.lean](Final.lean) proves the entire **H1** of [PR 273030](https://github.com/lefttosolve2/open-math-agents/pull/273030). It discharges the coverage hypothesis left over in the [earlier calculation](../README.md). Two parts of the upper bound are still open in this formalization.

| Theorem in `TwoContacts.Kernel` | Type |
| --- | --- |
| `coverage` | `TwoContacts.Coverage` |
| `degree_two_closed` | `H1` |
| `remaining` | `H2 → H3 → classicalRamsey 3 8 = 28` |

Here H1, H2 and H3 refer to the [exact parent reduction](https://github.com/ipt01titus/open-math-agents/blob/c1e0adcd3274f4202f9236de9935f0cc4e7aae32/reductions/RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.lean). They distinguish minimum degrees 2, 3 and 4 in a 20-vertex graph D obtained after choosing a first root. This directory is a reproducible research checkpoint. The project has not accepted this proof.

## What rules out degree two

If y has two neighbours a and b in D, deleting y, a and b leaves a triangle-free graph K on 17 vertices with no independent six. The [classification](../census/) covers K by seven explicit labelled graphs. There are also seven independent rows. Restrict each to K and allow it to grow to a maximal independent set. If the parent's conclusion fails, each independent set S of K must meet at least |S| of the seven rows.

For a, record its neighbours U in K and the row indices A containing a. Delete U from each enlarged row indexed by A. The original trace is preserved. If the trimmed rows with indices J all miss S, then |J| + |S| is at most 7. The bound is 6 if J is contained in A or if J avoids A and S avoids U. This [projection](../Projection.lean) applies separately to b.

The new theorem proves that for each possible row family there is a single group of masks covering **every** feasible U. By the [pair check](../Groups.lean), any two masks in the group miss a common independent five. This applies even to identical masks. The five vertices together with a and b form an independent seven in D, a contradiction.

## A restriction on the other cases

[Codegree.lean](Codegree.lean) drops the edge count, minimum-degree choice and maximality assumptions in the degree-two argument. In any triangle-free 28-vertex graph with no independent eight, each of two distinct nonadjacent vertices has at least three neighbours outside the other vertex's neighbourhood. Consequently

    |N(v) ∩ N(w)| + 3 ≤ min(deg(v), deg(w)).

In particular, four common neighbours require **both** degrees to be seven. The earlier argument in [Regular.lean](../Regular.lean) needed all vertices to have degree seven. For a first root of degree below seven the bound follows from R(3,6) = 18. At degree seven the new coverage theorem handles the remaining possibility directly, using the original seven rows.

## How the kernel checks completeness

1. [Pool.lean](Pool.lean) proves that a finite table contains a superset of every independent row. An insertion witness for each table row and vertex preserves all elements nonadjacent to the inserted vertex. Induction on the independent row gives the covering property.
2. [Selection.lean](Selection.lean) uses the weight |S| plus the number of already chosen rows missing S. At weight 7 all remaining rows must hit S. If the weight exceeds the number of chosen rows, at least one remaining row must hit S. Either rule can narrow the search.
3. [First.lean](First.lean) splits on the least available row index meeting an initial requirement. [WalkProof.lean](WalkProof.lean) proves by induction that every valid completion follows a certified path. The row positions are distinct but their values may repeat. The two branches either select an occurrence of a row or exclude that value from the remaining positions.
4. For each completed profile, [Engine.lean](Engine.lean) verifies a decision tree on 17 bits for U and seven for A. Each terminal node proves a violation of stability, a violation of a trimmed-row inequality or containment in a covering mask. [Tree.lean](Tree.lean) proves the soundness of these trees. [Permute.lean](Permute.lean) transports feasibility across a reordering of the seven positions.

The C++ programs only propose witnesses. All deductions, including the coverage of the enumeration, are checked in Lean with kernel reduction. [Controls.lean](Controls.lean) tests a genuine leaf and proves rejection of two deliberately damaged instructions. See the [axiom reports](lean-check.txt).

## Reproduce the proof

Use Lean 4.33.1 with the Open Math Agents environment and formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Follow the [earlier build instructions](../README.md) through `replay_lean.py` in a fresh directory. Keep that build, including the compiled classification. With `PACKAGE` still pointing at the **parent** of this folder, run from the same formal-conjectures checkout

```sh
lake env python3 "$PACKAGE/kernel/replay.py" "$PWD/two-contacts-build" "$PWD/degree-two-build"
```

The new output directory must be fresh. Python 3.9+ and a C++17 compiler with Clang or GCC bit operations and 128-bit unsigned integers are needed. The script runs Lean sequentially to limit peak memory. The generated inputs take several megabytes. Use `--generate-only` for a faster check of the generator without proof checking. The final axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`.

| Base | First choices | Complete profiles |
| ---: | ---: | ---: |
| 0 | 22 | 1,065 |
| 1 | 20 | 99 |
| 2 | 24 | 460 |
| 3 | 22 | 2 |
| 4 | 19 | 91 |
| 5 | 20 | 5 |
| 6 | 19 | 0 |
| **Total** | **146** | **1,722** |

These are generator statistics. The theorems use coverage and soundness directly, so no numerical census count is assumed. The profile totals agree with the two earlier independent checks. The present method does not handle the 16- and 15-vertex bases of H2 and H3. A proof for those cases must also account for three or four mutually compatible contacts, respectively.

The classification, first-root and density arguments and the provenance of the lower-bound graph are documented in the [parent research notes](../README.md). The project-specific submission draft remains separate from this research code.
