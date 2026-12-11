# Arbitrarily long delays before a smaller parameter meets the orbit

Let T(x) be x/2 on even x and (3x+1)/2 on odd x. Set N(t)=27648t−10 and M=19683. All parameters are positive integers. A smaller-parameter meeting is an equality Tⁱ(N(t))=Tʲ(N(u)) with 1≤u<t.

**Theorem.** In each of the following classes modulo 147456, for every pair of nonnegative finite deadlines F,J, an infinite arithmetic progression of starts has no smaller-parameter meeting with i≤F and j≤J.

    9004, 25388, 41772, 58156, 74540, 90924, 107308, 123692

These classes are exactly the lifts of t≡9004 (mod 16384) with 9 not dividing t. For the ninth lift, 9|t and T³(N(8t/9))=N(t) gives immediate strict descent. The theorem concerns the time to meet a smaller member of this progression. It leaves the Collatz conjecture open.

## Construction

Write Y(t)=Mt−5. Directly following the first ten parities gives T¹⁰(N(t))=Y(t) for every t. Thus any meeting at clocks i,j for N also gives a meeting at the **same** clocks for Y by applying T ten more times to both sides.

Choose p,d from the table, with d=2ᵉ. Choose A≥max(F,14) and B≥max(J,2), and impose

    Mt ≡ 4 (mod 2ᴬ),       dt ≡ p (mod 3ᴮ).

| p | d | t modulo 9 | t modulo 147456 |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 107308 |
| 1 | 2 | 5 | 123692 |
| 1 | 4 | 7 | 58156 |
| 1 | 8 | 8 | 25388 |
| 1 | 16 | 4 | 9004 |
| 1 | 32 | 2 | 74540 |
| 3 | 4 | 3 | 41772 |
| 3 | 8 | 6 | 90924 |

The Chinese remainder theorem gives one progression modulo 2ᴬ3ᴮ per row. The first congruence makes the first A steps from Y(t) odd, since Y(t)+1=Mt−4 and each odd step multiplies x+1 by 3/2.

## Why a smaller parameter cannot meet in time

In fact, while i≤A, a meeting is impossible whenever the comparison word from Y(u) has at most i+B odd steps, even if it has more than J total steps. Suppose the two Y-trajectories meet at time i from Y(t) and time j from Y(u). Reverse the j actual comparison steps from that endpoint. The inverse branches are E(x)=2x and O(x)=(2x−1)/3.

If j≤i, every inverse multiplies the shifted positive value x+1 by at least 2/3, so Y(u)+1≥(3/2)^(i−j)(Y(t)+1)≥Y(t)+1. If j=i+1 and there is an even inverse, that inverse multiplies x+1 by at least 3/2. The resulting lower bound gains a factor of 9/4 over using only 2/3 at each step, and again Y(u)≥Y(t). If j=i+1 and all inverses are odd, Y(u)+1=2(Mt−4)/3 cannot be an integer. It remains to consider j≥i+2.

Let t₀=p/d and y₀=Mt₀−5. Evaluate the same affine formulas at this rational reference point: take i copies of the odd forward formula, then the prescribed inverse word. These are evaluations of affine functions; the parity of the rational reference is immaterial. Denote the actual and reference values after ℓ inverses by xℓ and vℓ, and the number of odd inverses so far by hℓ. By linearity,

    xℓ − vℓ = M Lℓ(t−p/d),       Lℓ = 2^(ℓ−i) 3^(i−hℓ).

The reference inverse path stays positive. For ℓ≤i+e, induction gives vℓ+1≥(2/3)^ℓ(3/2)^i(y₀+1): the bound at its smallest is (Mp−4d)/3ᵉ>1 for every row of the table. For ℓ≥i+e, the difference formula shows vℓ is an integer. The powers of two cancel d, and dt−p is divisible by 3ᴮ while hℓ≤i+B. From a positive integer each prescribed inverse that gives an integer gives a positive integer. This proves positivity for the rest of the path.

Put g=2^max(e−(j−i),0). At the final point, g(vⱼ+5) is a positive integer multiple of M. Indeed xⱼ+5=Mu, and g Lⱼ(t−p/d) is integral by the same divisibility calculation. Therefore vⱼ≥M/g−5≥y₀. The last inequality uses d/g=2^min(e,j−i)≥p, which holds in every row for j−i≥2.

On the other hand, evaluating in shifted coordinates gives vⱼ+1≤Lⱼ(y₀+1): an odd inverse acts by exact multiplication by 2/3, and an even inverse sends x+1 to 2(x+1)−1. It follows that Lⱼ≥1. Finally, since t≥p/d,

    Y(u) = vⱼ + M Lⱼ(t−p/d) ≥ y₀ + M(t−p/d) = Y(t).

Thus no smaller u exists. This proves the claimed obstruction without exhaustive search or any assumption of Collatz convergence.

## A shorter construction when the forward clock is longer

If A≥J, the obstruction extends past A through every F≥A satisfying 2^(F−J)≤3^(A−J). At time A the shifted value is (3/2)^A(Y(t)+1). Any further forward step multiplies it by at least 1/2; each of at most J inverse steps multiplies it by at least 2/3. The displayed condition therefore keeps Y(u)+1≥Y(t)+1 at every additional time through F. Take B=J when J≥2.

For F=658 and J=57, A=437 suffices. In each listed parent class this produces an exceptional subprogression of relative density 1/(2^423·3^55). This is consistent with the earlier lower bound of 99.9998% for successful meetings at these deadlines.

For equal deadlines F=J=L≥14, one can take A=B=L. Each row then gives an obstructed positive t≤6ᴸ. More generally, every interval of 6ᴸ consecutive positive parameters contains such a t in each row. This explicitly relates the obstruction to input size, including when both clocks grow.

## Numeric check

Take the least positive solution of the two congruences with p=d=1, A=437 and B=57. It is the 527-bit parameter printed by the accompanying Python verifier. With j≤57 its first meeting with any smaller N(u) occurs at i=1842; the verifier produces a witness at j=41. This particular N(t) reaches 1 after exactly 4740 shortcut steps. These numerical facts illustrate the theorem and are not used in its proof.
