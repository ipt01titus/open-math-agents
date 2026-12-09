# The minimum-support-two branch of R(3,8)

This companion to [Left to Solve PR 240392](https://github.com/lefttosolve2/open-math-agents/pull/240392) covers both remaining incidence totals in `RamseyNumbers.ramsey_number_three_eight.R3.H2`. Two independent finite enumerations yield the same 9,813 support assignments up to permutations of the seven colors and the 21 rows. Each assignment has a certificate excluding every triangle-free graph with those supports. A Lean theorem checks the inference used in the certificates. The only remaining formal premise for this branch is the arithmetic completeness of the support enumeration. The sibling branch with a support of size one is a separate problem.

| Incidences | Size profiles | Representatives before full symmetry reduction | Distinct support assignments | Proof nodes before full symmetry reduction |
|---:|---:|---:|---:|---:|
| 48 | 10 | 3,090 | 1,734 | 15,076 |
| 49 | 13 | 16,050 | 8,079 | 68,089 |

## The finite problem

There are 21 rows. Each row i carries a support A(i) consisting of at least two of seven colors. Adjacent rows in a triangle-free graph have disjoint supports. A counterexample must satisfy Hall's cardinality inequality on every independent set of rows. The number of rows in each such set is at most the size of the union of their supports. An earlier kernel proof in the linked PR excludes a total support size of at most 47.

Each color class is independent and has at most seven rows. At total weight 48, six classes have size seven and one has size six. At total weight 49, all seven classes have size seven. A size profile records the sizes of all supports larger than two. The other supports have size two. Subtracting two from every row leaves a partition of six or seven into parts of sizes one through five. This yields exactly the 23 profiles tested.

The same PR gives a structural consequence at both weights. Two of the size-seven classes meet in exactly one row. The six remaining rows of one class admit a perfect matching to the six remaining rows of the other. The census below covers every allocation satisfying its numerical filters, including ones that could already be dismissed using this matching condition.

## Why the enumeration covers every candidate

1. A fixed two-color support occurs at most twice. All rows contained in a fixed three-color palette are pairwise nonadjacent, since their supports intersect. There are at most three such rows.
2. Inside a four-color palette U, a row of size three or four cannot have a neighbor. Among the size-two rows, the only possible edges join complementary pairs of colors. For each of the three complementary pairs of support types, take the larger multiplicity. Together with the isolated larger rows these give an independent set. Its size must be at most four.
3. If m rows lie in U, there must be at least max(0, m − 4) edges between them. Deleting one endpoint of each edge leaves an independent set. An edge counted this way joins two disjoint size-two supports and belongs to exactly one palette. Summing gives a lower bound E on the number of pair-to-pair edges.
4. A size-two row has at most five neighbors. Its neighbors are independent and their supports avoid its two colors. Each color class of size seven must have a neighbor of every row outside it, since adding a row with no such neighbor gives an independent eight.
5. For a larger row i, start with the colors missing from its support whose classes have size seven. Remove the colors carried by larger rows with supports disjoint from A(i). Each remaining color must occur on a size-two neighbor of i. If r colors remain, at least ⌈r/2⌉ such neighbors are needed. Summing this number over larger rows gives a lower bound M on mixed edges. With n size-two rows we must have 2E + M ≤ 5n.

The first enumeration fixes a largest support, chooses the weak color inside or outside it as appropriate, and generates the other larger supports. It removes equivalent tuples under relabelings preserving these choices. It then generates multiplicities of the 21 two-color supports with the required seven column sums. For an extra pruning rule, a doubled pair ab leaves room for at most one more row in each palette abc. If the pair-row column sums are dₐ and dᵦ and t larger triples contain ab, then dₐ + dᵦ + t ≤ 9. The second enumeration does not use this shortcut. It grows larger support multisets by adjoining one support at a time and canonicalizing under all color permutations, then fills the pair multiplicity matrix one row at a time. It compares actual canonical sets for equality for each profile. The comparison includes every profile with zero representatives.

## How to verify the result

Run the following command from this directory with Python 3.9 or later and a C++17 compiler. The certificate stream uses little-endian 32-bit words. Use a little-endian host.

```sh
python3 verify.py --out /tmp/ramsey38-census
```

This rebuilds both enumerations, searches the candidate graphs, checks every proof with an independent Python implementation, and compares 69 output digests against the manifest. Each node of a proof specifies rows with more members than available colors. A graph must insert an edge among them. The verifier branches over all remaining possibilities. An edge is unavailable precisely when its supports intersect, an earlier branch rejected it, or it completes a triangle with two previously accepted edges. A node with no possible edge closes the branch. This finite proof uses no heuristic assumption.

The accompanying `certificates.zip` contains the reference supports and trees. To check those trees directly, extract the archive to a fresh directory and run `python3 replay.py /path/to/extracted-directory`.

For the Lean checks, use the repository at this research revision and its prepared formal-conjectures checkout. The Mathlib version must match the checkout used by the Left to Solve client. Run from the same directory.

```sh
python3 verify.py --out /tmp/ramsey38-lean \
  --repo ../.. --lean-project ../../.oma/formal-conjectures --jobs 2
```

The Lean run builds 105 proof modules covering every distinct representative. It uses 45,485 certificate nodes after symmetry reduction. Each module proves that every triangle-free graph on its listed supports violates Hall's inequality. The final module combines those results. Its theorem `RamseyCensus.closes_minimum_two` recovers the exact minimum-support-two branch under the explicit `HistogramCoverage` premise. The coverage premise says that every admissible support histogram occurs in the checked table up to a permutation of the colors. Both C++ enumerations verify this premise computationally. Its Lean proof remains open. The theorem `closes_ramsey_number` combines this conditional result with the separate hypothesis for the minimum-support-one branch to recover the original Ramsey statement.

## Files

| File | Purpose |
|---|---|
| `extend.cpp` and `independent.cpp` | Generate the filtered support histograms by two methods and compare them up to symmetry. |
| `branch.cpp` and `replay.py` | Produce the graph-exclusion trees and validate all 19,140 before removing repetitions. |
| `Certificate.lean` | Prove soundness of the tree checker for arbitrary triangle-free graphs on the supplied 21 supports. |
| `Bridge.lean` | Transport the result through row and color permutations to the precise Left to Solve hypothesis. |
| `Necessary.lean` | Prove the graph-free necessary bounds and reduce coverage to equality of support multiplicities after a color permutation. |
| `Profiles.lean` | Derive the seven column totals, all 23 size profiles, small-palette bounds, and the maximum support size of five. |
| `Enumeration.lean` | Prove completeness of larger-support augmentation up to color permutations and of pair-multiplicity enumeration with fixed column sums. The four-color selection lemma justifies the complementary-pair bound. |
| `kernel.py`, `verify.py`, `manifest.json` | Regenerate the Lean modules, run the replay and end-to-end checks, and compare the reference files. |

Credit: @ipt01titus. The sources are distributed under the Apache License 2.0 of this repository.
