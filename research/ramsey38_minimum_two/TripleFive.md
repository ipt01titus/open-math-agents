# Excluding seventeen pair supports, three triples and one quintuple

Fix an independent set of seven vertices in a hypothetical triangle-free graph on 28 vertices with independence number at most seven. The support of an outside vertex is its neighborhood in the fixed independent set. Two adjacent outside vertices have disjoint supports. For every independent set of outside vertices, the union of its supports has size at least the size of the set. Otherwise, adjoining all unused vertices of the fixed seven-set gives an independent eight-set.

Assume that the 21 outside vertices have seventeen supports of size two, three of size three, and one of size five. Consider the 35 four-element subsets of the seven colors. Each pair support belongs to ten of them, and each triple belongs to four. They contain 182 row incidences in total.

Inside any four-color subset containing k rows there must be at least k − 4 edges. Deleting one endpoint of each edge leaves an independent set, which has at most four members by the union condition. Each edge counted this way joins two disjoint pair supports, and their union determines its four-color subset uniquely. Consequently there are at least 182 − 35 × 4 = 42 edges between pair rows.

The neighbors of any pair row are independent, and their supports lie in the remaining five colors. The union condition bounds its degree by five. The seventeen pair rows have combined pair-to-pair degree at least 84, just one below the upper bound of 85. At least sixteen of them therefore have five pair neighbors and have no larger-support neighbor. Among those sixteen, take five independent vertices using the previously formalized bound R(3,5) ≤ 14.

Among the three triple rows, two are nonadjacent by triangle-freeness. Each of their supports intersects the quintuple, so neither is adjacent to the quintuple row. Those three outside vertices and the five independent pair rows form an independent eight-set. This contradiction excludes the profile.

The Lean kernel checked the lemma `RamseyExtra.no_three_triples_and_five` with only `propext`, `Classical.choice` and `Quot.sound`. The result concerns one profile in the minimum-support-two branch. The complete formal equality R(3,8) = 28 is still open in this project.
