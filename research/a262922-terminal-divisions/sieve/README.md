# The cost of consecutive gcd divisions in A262922

Research note for Left to Solve, 10 December 2026. All logarithms are natural. Constants in asymptotic inequalities are absolute. The original conjecture asks whether the sequence can eventually be affine on each residue class of a positive stride for any offset R ≥ 4 and any positive initial value. It remains open.

## A bound for the actual recurrence

Consider L consecutive updates with moduli a, a+1, …, a+L−1, positive inputs B₀, …, Bₗ, and divisors gᵢ = gcd(Bᵢ,a+i) ≥ 2. Thus Bᵢ = gᵢ Bᵢ₊₁. Put G = ∏gᵢ. For all sufficiently large L there is an absolute c > 0 such that

    log G ≥ c L √(log L).

This holds for every starting index and every input. Merely requiring gᵢ to divide the modulus loses the information that the later inputs divide the earlier ones.

**Proof.** Write X = floor(L/2), use the first 2X steps and set H = log G. Fix a sufficiently small absolute η > 0, to be specified below, and let z = X^η. Let P consist of the primes p ≤ z dividing the midpoint input Bₓ. Throughout the first half, p divides every input. Every multiple of p among its X moduli therefore contributes log p to H. Contributions of distinct primes at a single step add, since their product divides its gcd. There are at least floor(X/p) such multiples. For large X, z ≤ X/2 and hence

    A = ∑_{p∈P} (log p)/p ≤ 2H/X.

Write V = ∏_{p∈P}(1−1/p). Uniformly over these sets, V ≥ c₁/(1+A). Indeed set y = exp(1+A). For p ≤ y, Mertens' product bound gives an inverse product O(1+A). For p > y the sum of 1/p over P is at most A/log y ≤ 1. Its inverse product is at most exp(2).

In the second half count the moduli avoiding every prime in P. Apply the fundamental lemma of the combinatorial sieve to this interval of X consecutive integers, with sieve level D = √X and s a sufficiently large fixed constant. Set η = 1/(2s), so z = D^(1/s). For primes in P remove the zero residue, and for all other primes remove no residues. For squarefree d composed of primes in P the count is X/d + O(1), with absolute error at most one regardless of the interval's location. It is zero at d with a disallowed prime. The dimension-one product condition follows from the same condition for all primes by Mertens' theorem. The fundamental lemma gives X V (1+O(exp(−s))) + O(√X). The constants are uniform in P and the translate. First choose s large; then V ≫ 1/log(2z) absorbs the additive error for large X. At least c₂ X V moduli survive.

At each surviving modulus, gᵢ ≥ 2 divides both that modulus and Bₓ. Every one of its prime factors exceeds z. Thus H ≥ c₂ X V log z. Together the estimates give (H/X)(1+2H/X) ≫ log X. This proves the bound.

The finite product divisibility and midpoint argument are checked by Lean in [DivisionRun.lean](DivisionRun.lean). The analytic part above is a written application of the sieve. See [Tao, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) or [Lagarias, Fundamental Lemma of the Combinatorial Sieve](https://websites.umich.edu/~lagarias/675notes/Estimate5-2015.pdf).

## Application to an affine tail

Use update modulus m, positive stride T and normalized slope s, the increase over T divided by T. The known reduction gives 0 ≤ s ≤ 6. The reset-free branch is already excluded. At a proportional reset an input of slope u/q in lowest terms equals m u/q, and the next class is constant. Thus q divides both m and T. Between resets the slope updates are s+1 at an addition and s/g at an ordinary division. On a sufficiently late lift the ordinary divisors are the gcds of the actual positive inputs and their consecutive moduli.

For completeness, write b for the input at m and w = (m+R−1)s−b. Immediately after a reset w < 0 and s = 0. Addition sends (s,w) to (s+1,w+s), and ordinary division sends it to (s/g,(w+s)/g). The strict inequality w < 5s+6 persists, since s ≤ 5 before an addition and s ≤ 6 otherwise. Immediately after an addition w/s < 6. Each following ordinary division increases w/s by one. Immediately before a positive-to-zero reset, w/s = R−1. There was an addition since the previous reset, as the intervening slope must become positive. Consequently at least L = R−6 ordinary divisions precede the reset for large R.

On these L steps the initial slope is G u/q ≤ 6. Hence 6q ≥ G, and for all sufficiently large R

    log(6 gcd(m,T)) ≥ log(6q) ≥ c R √(log R)

with an adjusted absolute c > 0. In particular this is a lower bound for log(6T), and a positive reset modulus m must itself be at least exp(c R √(log R))/6. This also improves the previous order R log log R for the period bound. The result gives no finite upper bound on T for a fixed R.

[Problem and exact target](https://lefttosolve.com/p/oeis-a262922) · [Terminal-block reduction](https://github.com/ipt01titus/open-math-agents/blob/62906f79b1c15b0c6d5126eac5aa8f5d59244b36/reductions/oeis-a262922.R2.H2.R1.lean) · [Earlier bounds and verification programs](https://github.com/ipt01titus/open-math-agents/tree/ade4a0e00adaa1461efd24cb2940ac2d3a8866d7/research/a262922-terminal-divisions)

## A matching construction for the local block

For every sufficiently large L there is an affine family of L genuine consecutive divisions followed by a proportional reset, simultaneously valid on all its positive lifts. Its stride T satisfies log T = O(L √(log L)). This establishes the order of magnitude for local blocks. Closing the full cycle requires further constraints between such a block and the remaining updates of the same orbit.

Take y = exp(√(log L)). For t = 1,…,L let fₜ be the part of t supported on primes at most y, with multiplicity. For each t with fₜ = 1 replace fₜ by a different auxiliary prime rₜ in (L,L²). The fundamental lemma on [1,L] gives O(L/log y) such t (use the same fixed sufficiently large s, level y^s ≤ √L for large L, and Mertens' product estimate). The prime number theorem supplies enough auxiliary primes. Put G = ∏fₜ and q = G−1. From the prime valuations of L! and Mertens' estimate ∑_{p≤y} log p/(p−1) = O(log y),

    log G ≤ L ∑_{p≤y} (log p)/(p−1) + O((L/log y) log L)
          = O(L √(log L)).

Choose k by the Chinese remainder theorem with the following residues.

| Prime range | Congruence on k |
| --- | --- |
| p ≤ y | k ≡ 0 modulo the smallest power of p exceeding L |
| y < p ≤ L | k ≡ 1 modulo p |
| Assigned rₜ | k ≡ −t modulo rₜ |

Let M be the product of these pairwise coprime moduli. Take M < k ≤ 2M, and let j = qk, T = qM. Chebyshev's bound gives ∑_{p≤L} log p = O(L). The powers at p ≤ y cost at most O(y log L) in log M, and the auxiliaries cost O(L log L/log y). Hence log T = O(L √(log L)).

At modulus j−t in decreasing order t = L,…,1 use input kFₜ, where Fₜ = ∏_{i=1}^t fᵢ. Its gcd with j−t is exactly fₜ. For p ≤ y, the p-adic valuation of j−t is exactly that of t, and Fₜ includes this p-part. The auxiliary rᵢ divides j−t exactly when i=t, because q ≡ −1 modulo rᵢ and t,i ≤ L < rᵢ. When i=t the input has exactly one such factor. Any remaining common prime must divide k and j−t, hence t. Such a prime would be at most L and is already accounted for or is excluded by k ≡ 1 modulo p. This proves the gcd identity. After L divisions the input is k at modulus qk, giving a reset to 1. The proof holds with k replaced by k+hM for every h ≥ 0. The normalized slopes are Fₜ/q, starting at G/(G−1) ≤ 2 and ending at 1/q before the reset.

Each individual block occurs in a positive orbit for any chosen R, including R = L+6. To extend it backwards to the initial index, prescribe input m times the desired output at every earlier modulus m ≥ 2. Its gcd with m is m, so the recurrence makes the required division. This backward extension can choose a different initial value for each lift. It does not construct an infinite affine tail from a common initial value.

[check_blocks.py](check_blocks.py) reproduces exact examples with the Python standard library. Run with Python 3 and assertions enabled. Its default run exhausts lengths 2 through 128 at the cutoffs selected in the code. It certifies each affine edge on all translates by checking the prime factors of the determinant of its two linear forms. For forms divided by the proposed gcd, their base values are coprime. A simultaneous zero modulo p therefore exists exactly when p divides their determinant and at least one of the two increments is nonzero modulo p. The checker verifies the complementary condition for every determinant prime, and checks that the remaining cofactor is one.

## Extending past the reset

One can require a growing number of subsequent updates and retain the same upper order for the stride. Set R = L+6 and K = floor(log₂(L/log L)) for large L. The blocks above extend through the next K updates on a common subprogression with log T still O(L √(log L)).

Use j for the varying reset modulus. At the next update (modulus j+1) the input is 1. At step t write the input as (vj+w)/A, integral throughout the current progression, with A positive and integer v,w. Initially (v,w,A) = (0,1,1). The gcd with j+t divides |E| whenever E = w−vt is nonzero, since A times the input minus v times the modulus is E. Multiply the current stride by |E|. Both integer coordinates are then constant modulo |E|, so their gcd with each other is fixed. For gcd one replace (v,w,A) by (v+A,w+A(t+R),A). For fixed gcd g ≥ 2 replace A by Ag. If E is zero, the input equals (v/A)(j+t); on sufficiently late positive lifts the next input is the reduced numerator of v/A and the argument restarts from that constant.

For a uniform bound put Bₜ = max(2,|v|,|w|,A) before step t. With C = 2(R+K+3), every branch satisfies Bₜ₊₁ ≤ C Bₜ², and each stride multiplier is at most (K+1) Bₜ. Thus log Bₜ = O(2ᵗ log C), and the cumulative increase in log stride is O(2ᴷ log C + K log(K+1)). This is O(L) for the stated K and adds a lower-order cost. The construction permits a fixed finite number of extra forward steps as well. It supplies no return map to the first phase with a single common initial value.

## Verification record

Lean 4.33.1 checked the finite product theorem for the project sequence, `A262922.DivisionRun.sequence_first_half_product`. Its axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`. The project statement is required for the import. The local project checker also accepted the exact existing PR reduction at commit `62906f79b1c15b0c6d5126eac5aa8f5d59244b36` (file blob `1e7522adcdaff311ee99eee7ccfc4ff1860b3d1b`). These checks cover separate claims from the written asymptotic estimate and from the open conjecture.

The Python default run verified 471 constructions and 31,393 affine gcd identities. The largest stride before extending the block had 1,342 binary digits. The program also replayed 2,903 following transitions on each of four translates of the refined progressions.
