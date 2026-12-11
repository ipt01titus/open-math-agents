# How often a fixed Collatz meeting deadline fails

Let T be the shortcut map, with T(x) = x/2 on even x and T(x) = (3x+1)/2 on odd x. Use the predecessor rank S from the accompanying deadline verifier. Its weights c on residues 1, 2, 4, 5, 7, 8 modulo 9 are respectively 11, 6, 12, 13, 12, 12. For a positive integer y coprime to 3, S(y) is the smallest c(x mod 9)x over 3-coprime predecessors x of y. Thus 4y−2 ≤ S(y) ≤ 26y. The lower bound is attained for y ≡ 17 modulo 27.

Fix one of the 207 classes r modulo Q = 27·1024 identified by collatz_deadline_verifier.py. For 0 ≤ J ≤ 16 let d(F,J,r) be the relative natural density in r of starts n for which there are no i ≤ F, j ≤ J and positive 3-coprime m satisfying
Tⁱ(n) = Tʲ(m) and S(m) < S(n). Both clocks may be zero. Relative density takes the cutoff on n to infinity for each fixed F and J.

**Result.** With p = log(2)/log(3) and H(p) = −p log₂ p − (1−p) log₂(1−p),

    lim as F → ∞ of d(F,J,r)^(1/F) = 2^(H(p)−1) = 0.9659065532…

The rate is identical in each of the 207 classes, including when J = 0. It is an exponential rate, not a limit for the ratio of successive densities.

## Existence of density and the upper bound

Every prescribed word of F shortcut parities determines one class modulo 2^F. Indeed, after i prescribed steps the image on its class is affine with odd stride 3^h as the parameter increases, where h is the number of odd steps. The next parity thus singles out one of the two lifts. Powers of 3 can be prescribed independently by the Chinese remainder theorem.

For F ≥ 10, restrict n modulo 2^F·3^(J+3). Each orbit prefix is affine on each progression. Reverse words use the branches 2y and (2y−1)/3, the latter when y ≡ 2 modulo 3. Through J inverse steps their admissibility is fixed and every surviving candidate has fixed residue modulo 27. Its rank, when defined, is affine there. Finitely many affine comparisons decide the event, so each progression is eventually entirely in or entirely out. This proves existence of the stated density.

For a fixed forward word with h odd steps, T^F(n) = (3^h/2^F)n + O_F(1). Since T preserves coprimality to 3, the endpoint itself is eligible for j=0. If 26·3^h < 4·2^F, every sufficiently large start with that word has a lower-ranked endpoint. Consequently

    d(F,J,r) ≤ 2^(10−F) · sum binom(F,h),

where the sum is over 0 ≤ h ≤ F with 26·3^h ≥ 4·2^F. The factor 2^10 accounts for the ten binary digits already fixed by r. The sum starts at pF + O(1). Since p > 1/2, Stirling's formula and the ratio of consecutive terms bound the density by O(F^(−1/2)·2^((H(p)−1)F)).

## A matching exponential lower bound

The finite input to the proof is the obstruction verified by collatz_deadline_verifier.py. In every one of the 207 classes it supplies one residue modulo 2^44·3^19 with two properties. No lower-ranked start reaches an endpoint of times i < 44 in at most 16 steps. Steps with indices 10 through 43 are all odd. This progression has relative density c = 2^(−34)·3^(−16) in its parent.

Write y = T^44(n). Each shortcut step sends x+1 to at least (x+1)/2, and an odd step multiplies x+1 by exactly 3/2. Hence

    y+1 ≥ (3/2)^34 (n+1)/1024 > (3/2)^16 (n+1),

since (3/2)^18 > 1024. At any endpoint satisfying this last strict inequality, each inverse step multiplies the shifted value x+1 by at least 2/3. Every positive candidate m within 16 inverse steps therefore exceeds n and satisfies S(m) ≥ 4m−2 > S(n).

Now put L = F−44 ≥ 1 and h = ceil(pL). Among length-L words with exactly h odd steps, at least binom(L,h)/L have the following property: every prefix of length k contains at least pk odd steps. To see this, give an odd step score log(3)−log(2) and an even step score −log(2). The total score is nonnegative. Rotate the word to start just after a minimum of its partial sums (including the empty sum). Every rotated partial sum is nonnegative. At most L words can rotate to any single word.

Along any such extension the shifted value stays at least y+1, because the multiplicative lower bound for each prefix is 3^(number of odd steps)/2^k ≥ 1. Thus the absence of a witness persists throughout the extension. Each extension occupies exactly 2^(−L) of the initial progression, by the parity-word property and coprimality of the binary and ternary moduli. This proves the explicit bound

    d(F,J,r) ≥ 2^(−34)·3^(−16) · binom(L,ceil(pL))/(L·2^L).

Stirling's formula gives a lower bound of order F^(−3/2)·2^((H(p)−1)F). Taking F-th roots of this and the upper bound proves the result.

## Scope

This gives density zero to starts in these classes that never have a lower-rank witness. A density-zero exceptional set can contain individual positive integers. Neither a deadline guaranteed for every start nor universal convergence follows. The argument uses integer computation for the finite prefixes and a mathematical proof for the unbounded deadline. It has not been formalized in Lean.
