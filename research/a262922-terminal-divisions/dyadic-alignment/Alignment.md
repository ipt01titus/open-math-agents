# A denominator obstruction at a second signed alignment

This independent partial result strengthens the early-alignment alternative of [the prime-power comparison](../prime-power-depths/README.md), desk note 2617113. It builds on the dyadic window and rational reconstruction argument of @CleitinBala (2385892), the observation about competing resets (2397295), and the [one-prime shifts](../one-prime-shifts/README.md).

Let $R\ge47$. Take the ordinary signed recurrence with $y_1=1$, $g_i=\gcd(y_i,i)$. When $g_i=1$ add $R+i$ to $y_i$, otherwise divide by $g_i$. Define $G_1=1,A_1=0$. On a division multiply $G$ by $g_i$. On an addition add $G$ to $A$. Leave the other coordinate unchanged. Set $B_i=v_2(G_i)$.

Suppose a mixed affine period has first positive reset $J$ from a sufficiently late multiple of the period. Write $n/q$ for the reduced slope at offset 1. As in Sections 2 and 5 of the prime-power comparison, its signed path through $J$ is precisely the one above. In particular
$$
 J(n+qA_J)=qG_Jy_J,\qquad J\ge 2^{R-6}/6,\qquad
 1/R<n/q<1/(R-7).
$$
The slope range follows from $s_1=s_0/y_0$, $y_0=(R-1)s_0-w_0$, $s_0\ge1$ and $-1<w_0<6s_0$. Ordinary transport gives $G_i s_i=s_1+A_i$.

**Claim.** In the early-alignment alternative, with the distinct earlier initial slope $c/j=G_j y_j/j-A_j$ and $2^{R-6}/6\le j<J$, we have
$$
 2^{B_j}\mid qc-jn,\qquad
 q>\frac{R(R-7)}{7j}\,2^{B_j}
 \ \ge\ \frac{R(R-7)}{7j}\,2^{j/(100\log_2 j)} .
$$
Thus the early alignment forces a doubly exponential lower bound in $R$ on the **initial reduced denominator itself**. The previously known real separation bounds the reset distance. The claim is conditional on the earlier alignment, and does not assert such an alignment always exists.

## 1. A uniform supply of factors of two

Here is a short version of the argument of note 2385892 with a twelve-position test. For a prime $p>100R$, take $i=p$ if $R$ is even and $i=2p$ otherwise. We claim an even gcd occurs in $[i-9,i+2]$.

Assume the contrary. At every even index in the window the input is odd. On an even-start triple the first update preserves parity for even $R$, forcing the middle step to divide. For odd $R$ the middle update preserves parity, forcing the first step to divide. Thus all of $i-8,i-6,i-4,i-2,i$ divide by odd numbers at least 3. In each consecutive pair of designated positions one divisor is at least 5, since 3 cannot divide two integers differing by 2.

Put $L=i+R$. We have $y_{i-8}\le 7L$ since there are at most three consecutive additions. Before the first division this follows from $y_1=1$, and a division followed by up to three additions takes an input at most $7L$ to at most $7L/2+3L$. A designated pair of steps two apart gives $y_{k+2}\le y_k/g_k+L$. Applying two such inequalities gives $15y_{k+4}\le y_k+20L$. Thus
$$
 225y_i\le327L,\qquad 27y_{i-2}\le46L,
$$
where the second estimate just uses three factors of 3. So $2y_i<3i$. If $i-1$ adds then $y_i>i$, and if it divides then $9y_i\le y_{i-2}$ and $2y_i<i$. Neither range permits $p\mid y_i$ since at $i=2p$ the value must be odd. But $g_i$ is odd and greater than one, so must be $p$. This is a contradiction.

For $X\ge2^{R-9}$ take $m=\lfloor(X-3)/4\rfloor$. For each prime $100R<p\le 2m$ the window ends before $X$, and each even hit accounts for at most 12 primes. The elementary estimate $\pi(2m)\ge m/\log_2(2m)$ follows from $\binom{2m}m\ge2^m$ since each prime contributes a power at most $2m$ by the factorial valuation formula. Consequently
$$
 B_X\ge \frac{m/\log_2 X-100R}{12}\ge \frac{X}{100\log_2 X}.
$$
Indeed $m\ge X/5$ and $X/\log_2 X\ge \sqrt X\ge 2000 R$ for $R\ge47$.

## 2. Passing the precision back to the earlier index

At $J$, $2^{B_J-v_2(J)}\mid n+qA_J$. In particular $q$ is odd by coprimality. The real separation from the comparison is
$$
 2^{\lfloor(j-1)/4\rfloor}<6jJ.
$$
It follows by multiplying the difference of the two slopes at $j$ by $G_j$: their denominators divide $j$ and $J$, and equality would give the original center a reset at $j$. For $j\ge2^{38}$ the separation implies $J>2^{j/5}$. Hence
$$
 B_J-v_2(J)\ge J/(200\log_2 J)>j\ge B_j.
$$
For the last inequality use $G_j\mid(j-1)!$. As $G_j\mid A_J-A_j$, we get $2^{B_j}\mid n+q A_j$. We also have $c+jA_j=G_j y_j$. Elimination gives the required nonzero determinant divisible by $2^{B_j}$. Both initial slopes lie strictly between $1/R$ and $1/(R-7)$ by the center inequalities, so $|qc-jn|<7jq/(R(R-7))$, proving the claim.

## 3. Reconstructing a bounded slope

Given $Q$, choose $M$ a power of two greater than $2Q^2$ with exponent at most $J/(200\log_2 J)$. The lower bound on $J$ allows this choice for all the tests here. At the first $i$ with $M\mid G_i$, the residue $r=-A_i\bmod M$ has stabilized. The true $n/q$ must satisfy $n\equiv rq\bmod M$. There is at most one reduced solution with $1\le n,q\le Q$, by the same determinant argument.

[check_dyadic.py](check_dyadic.py) starts with the lattice basis $(M,0),(r,1)$, applying Euclidean row operations until the first coordinates satisfy $a>Q\ge c\ge0$. The second coordinates $b,d$ have opposite signs or one is zero. If $|d|>Q$, any nonzero combination with coefficients of the same sign using the first row exceeds $Q$ in the first coordinate in absolute value. With opposite signs and a nonzero second coefficient the second coordinate exceeds $Q$ in absolute value. The individual rows also fail. Otherwise every solution in the box is parallel to $(c,d)$ by the determinant bound, so it suffices to test its primitive form. For $Q=2^{512}$ the test alone excludes such denominators for $7\,500\,001\le R\le7\,510\,000$. The [main computation](README.md) removes the denominator restriction for that whole interval and more.

[Window.lean](Window.lean) and [Alignment.lean](Alignment.lean) check 13 supporting inequalities and divisibility steps. The general growth estimate, transfer from affine sequences, and comparison of the two centers are written arguments.
