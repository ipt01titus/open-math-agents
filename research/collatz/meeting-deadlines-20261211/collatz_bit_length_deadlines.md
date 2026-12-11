# Collatz meeting deadlines at a specified input size

Use the shortcut Collatz map T and unit predecessor rank S of collatz_deadline_verifier.py. Write r for any of the 207 obstructed classes modulo 27·1024 identified there. For n in r, a witness is a unit m (a positive integer coprime to 3) with S(m)<S(n) and Tⁱ(n)=Tʲ(m). Fix an allowed comparison time 0≤J≤16, so that j≤J. Let M(k,F) count n in r in [2ᵏ,2ᵏ⁺¹) without a witness at i≤F. Put a=log₂3, p=1/a, H(x)=−x log₂ x−(1−x)log₂(1−x), and ρ=2^(H(p)−1).

**Results.** As k tends to infinity,

    M(k,k) = Θ(2^(k H(p)) / k^(3/2)),       H(p) = 0.949955527188330…

For every k≥75 there is also a start in this interval with no witness by forward time floor(ak)−75. In particular any rule B(n)≤c log₂ n+O(1) with c<a fails infinitely often in every one of these classes when the comparison clock is capped at 16. The true trajectory of an individual start can take much longer than the lower bound. Neither statement gives a deadline for all starts.

## Upper count from prefix parities

S(n)=4n−2 in r, and 4x−2≤S(x)≤26x on units. Every forward iterate of n is a unit. Thus a start with no witness through k must have yᵢ=Tⁱ(n)≥(4n−2)/26≥n/7 throughout, for n≥7. Let λᵢ=3^h/2^i for the first i parities, of which h are odd. Multiplying the exact odd-step correction factors gives

    yᵢ ≤ n λᵢ exp(7k/(3n)).

For sufficiently large k and n≥2ᵏ this forces λᵢ≥1/8 for every i≤k. The k-step parity word is in bijection with n modulo 2ᵏ: each parity prefix leaves an odd stride in its endpoint as n ranges over successive members of its binary class, giving one lift for each next parity. Each word therefore occurs once in this interval before restricting to r.

Give an odd letter score ln(3/2) and an even one −ln 2. Words with λᵢ≥1/8 have all partial scores at least −ln 8. Prepending six odd letters makes every partial score nonnegative, since (3/2)^6>8. Let qₜ be the probability of nonnegative partial scores through t in an equally weighted binary word. The upper count is at most 2^(k+6) q_(k+6).

For clarity, qₜ=O(ρ^t/(t+1)^(3/2)). The Sparre Andersen identity states that its generating series is exp(Σ bₜ z^t/t), where bₜ is the probability of a nonnegative final score. Here bₜ = Pr(Bin(t,1/2)≥pt) = O(ρ^t/√t) by Stirling's bounds and a geometric bound on the binomial tail. After replacing z by z/ρ the coefficients inside the exponential are bounded by C uₜ, where uₜ=(1+t)^(−3/2). The convolution u*u≤D u holds for a constant D by splitting the sum halfway and summing the smaller index. The ℓ-fold term of the exponential thus has coefficients bounded by C^ℓ D^(ℓ−1) uₜ/ℓ!, which sum to O(uₜ). This proves the claimed upper count. The identity used here is equation (2.1) of Bauer, Godrèche and Luck, with its combinatorial proof in Appendix A. [Paper](https://arxiv.org/abs/cond-mat/9905252)

The same argument sharpens the previous fixed-F natural-density upper bound to O(ρ^F/F^(3/2)): take n→∞ at fixed F first, and multiply the unrestricted parity fraction by at most 2^10 to condition on r. The previous density lower bound already has that polynomial order.

## Lower count in every interval

The finite verifier gives one progression modulo 2^44·3^19 in each r excluding witnesses for i<44, even at J=16. After 10 initial steps it has 34 consecutive odd steps. At i=44 the shifted iterate exceeds (3/2)^16(n+1), since every step multiplies x+1 by at least 1/2, odd steps multiply it by exactly 3/2, and (3/2)^18>1024. While this height bound holds, reversing at most 16 steps leaves m+1>n+1. Hence S(m)≥4m−2>S(n).

Force 54 further odd letters to time 98. Since (3/2)^54>2^31, the resulting shifted height exceeds 2^31·(3/2)^16(n+1). For k>129 put P=k−31 and L=P−98. Append length-L words with h=ceil(pL) odd letters and nonnegative partial scores. There are at least binom(L,h)/L of these: rotate any such word of total nonnegative score just after a minimum partial sum, with at most L preimages per rotated word. Throughout this extension the shifted height stays at least its level at time 98. After time P any 31 further steps lose at most a factor 2^31, so the necessary height persists through k.

Each prescribed word through P, with the original ternary condition, gives a distinct class modulo 2^P·3^19. Since 3^19<2^31, every such class has a representative in [2ᵏ,2ᵏ⁺¹). Thus the binomial lower count applies directly to actual starts in this interval. Stirling's bounds yield Ω(2^(k H(p))/k^(3/2)), completing the two-sided estimate.

## A longer obstruction for at least one start per class

For k≥75 set P=k−31≥44 and prescribe only odd steps from time 10 through time P−1, retaining the original ternary residue. The same modulus argument places a start in the required interval. Its shifted height at time P is at least (3/2)^(P−10)(n+1)/1024. Even after t arbitrary steps it is at least 2^(−t) times this. For

    t = floor((P−26) log₂(3/2) − 10)

this is at least (3/2)^16(n+1). Equality would still exclude a strictly smaller rank. The earlier certified prefix and the odd steps cover all preceding times. The horizon P+t is at least floor(k log₂3)−75. This proves the claimed lower bound on any universal deadline under the comparison-time cap.

**Checked example.** For k=256 and r=71 the seed

    145217550935419287690962515260676936836604017982497562840847966170237005115463

is obtained by retaining ternary residue 71 modulo 3^19 and using the first representative in the interval with the prescribed 225 parity bits. Enumerating all reverse words of length ≤16 at each successive endpoint gives the first eligible forward time i=902. The endpoint itself witnesses descent there (j=0). To reproduce the check, start a depth-first search at each Tⁱ(n), branching from y to 2y and additionally to (2y−1)/3 if y≡2 modulo 3. At each node of depth at most 16 test coprimality to 3 and strict rank descent. The finite prefix certificates and these computations use integer arithmetic. The argument has not been checked in Lean.
