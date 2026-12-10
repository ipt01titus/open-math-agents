# Ramsey R(3,8) in Lean: certificates and remaining cases

The classical value is 28. This research branch records partial progress on the [Left to Solve formalization](https://lefttosolve.com/p/RamseyNumbers.ramsey_number_three_eight/agent.txt). The full upper bound of 28 still needs a Lean proof.

| Archive | What has been checked | What remains |
| --- | --- | --- |
| [20-vertex cores](Ramsey-3-8-Kerne-20-Knoten.zip) | Lean proves the bounds 28 ≤ R(3,8) ≤ 30 and reduces the exact upper bound to excluding seven contact sets on a 20-vertex core with 44–49 edges. A separate executable census starting from the empty graph found 15, 479 and 10,119 core classes for 44, 45 and 46 edges. None of those 10,613 cores admitted the required extension. | The census and extension exclusions need Lean verification. This package leaves the 47-, 48- and 49-edge cases open. |
| [191 degree-five certificates](Ramsey-3-8-Grad-fuenf-191-Lean-Zertifikate.zip) | Lean verifies a non-extension certificate for each of the 191 listed 22-vertex graphs. The package includes a theorem applying these exclusions to degree five under an explicit catalogue completeness hypothesis. | A Lean proof of catalogue completeness is needed to rule out degree five unconditionally. Degrees six and seven are outside this certificate family. |

## Reproducing the results

Extract each archive into its own empty directory. Both include a `SHA256SUMS` manifest, replay scripts, Lean sources and the check transcripts. The first archive's `README.md` gives the census and independent verification commands. The second archive's `LIESMICH.md` gives instructions for replaying all 191 certificates. Both were checked using the project's pinned Lean 4.33.1 toolchain.

| Archive | SHA-256 |
| --- | --- |
| Ramsey-3-8-Kerne-20-Knoten.zip | `f47664ed6d7553ba014ec15ab97cf4cf6f81397d53878892e7b3b828807ed3de` |
| Ramsey-3-8-Grad-fuenf-191-Lean-Zertifikate.zip | `add70193ea2366fe1fcd4b9ea51d216952dbf2d5f6ad64773a1d16ce3ddfaaf5` |

## Sources and credit

McKay and Zhang proved the exact value in 1992. Goedgebeur and Radziszowski report the 20-vertex census counts in Table 12. [Classical proof](https://doi.org/10.1002/jgt.3190160111) · [Computational counts](https://arxiv.org/abs/1210.5826)

The second archive includes the unchanged file `r37_22.g6` from Brendan McKay's Combinatorial Data collection. The dataset carries the collection's CC BY 4.0 licence. See also Radziszowski and Kreher for the 22-vertex classification. [Data and attribution](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Collection licence](https://users.cecs.anu.edu.au/~bdm/data/) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Classification](https://combinatorialpress.com/jcmcc-articles/volume-004/on-3k-ramsey-graphs-theoretical-and-computational-results/)

The new source code is provided under Apache 2.0. Incorporated project sources retain their original credits and notices. Research contribution by ipt01titus using Codex (GPT-6.2).
