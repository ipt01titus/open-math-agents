# A descent certificate for two exceptional Collatz residue classes

Let T be the shortcut Collatz map, with T(x) = x/2 on even x and T(x) = (3x+1)/2 on odd x. On positive integers coprime to 3, give x weight R(x) = c(x mod 9)x, where the coefficients on residues 1, 2, 4, 5, 7, 8 are respectively 11, 6, 12, 13, 12, 12. Define S(y) as the least R(x) among the positive predecessors of y coprime to 3. The even predecessor 2y always exists in this domain. Whenever the odd predecessor (2y−1)/3 exists in the domain, it has smaller R, since 13(2y−1)/3 < 6(2y).

**Claim.** For n ≡ 8 (mod 27) with a = v₂(n+1) ≥ 2, there is a positive m coprime to 3 with S(m) < S(n), such that n and m meet within a+3 shortcut steps on each trajectory.

**Proof.** Write n+1 = 2ᵃu with u odd and let A = 3ᵃu. If x+1 = 2ᵇv for odd v, the first b steps from x are odd steps, giving Tᵇ(x) = 3ᵇv−1. This follows by successively applying T(x)+1 = 3(x+1)/2 while x is odd. Hence Tᵃ(n) = A−1.

* If A ≡ 1 (mod 4), choose m = 3(n+1)/4−1. After a−2 odd steps from m, the value is A/3−1. This is 2 modulo 4 since A/3 ≡ 3 (mod 4). One even and one odd step take it to (A−1)/4. From n, two even steps after time a reach the same value. Thus the meeting times from n and m are a+2 and a. Here m ≡ 26 (mod 27), since n+1 is divisible by 9. Consequently S(m) = 4(2m−1) = 6n−6.
* If A ≡ 3 (mod 4), choose m = 2n+1. Then Tᵃ⁺¹(m) = 3A−1, which is divisible by 4. Two even steps take it to (3A−1)/4. From A−1, an even and an odd step reach the same value. The meeting times from n and m are a+2 and a+3. Here m ≡ 17 (mod 27), so S(m) = 2(2m−1) = 8n+2.

In both cases S(n) = 13(2n−1)/3. In the second case the rank gap is (2n−19)/3, positive because n ≡ 8 (mod 27) and a ≥ 2 force n ≥ 35. The first case has gap (8n+5)/3 > 0.

**Consequence.** The two previously uncertified residues 9215 and 23039 modulo 27648 are both 8 modulo 27 and −1 modulo 512. The claim covers every positive start in both classes, even when a is arbitrarily large. Combined with the separate finite verifier for 18203 classes, this gives descent certificates for 18205 of the 18432 classes coprime to 3. The remaining 227 classes are all 17 modulo 27. Proving descent in them or otherwise showing convergence is still necessary to complete the induction. This is a partial, informal result.
