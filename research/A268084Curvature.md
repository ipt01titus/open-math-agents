# Counting types near a smooth prefix path

This extends the slope argument of [A268084Parabola.md](A268084Parabola.md), motivated by the quadratic construction of [Elyot Grant](https://arxiv.org/abs/1012.0524). The result is a partial mathematical bound for [A268084](https://oeis.org/A268084). The unrestricted problem remains open. These arguments have not been formalized in Lean.

Let $w_n$ be binary words of length $n$ with prefix counts of ones $P_n(i)$ for $0\le i\le n$. Let $T(w_n)$ be the number of different anagram classes of nonempty abelian squares in $w_n$. Represent a class by the pair $(d,k)$ of its half-length and its number of ones per half. It occurs precisely when some integer centre $i$ with $d\le i\le n-d$ satisfies

$$
P_n(i)-P_n(i-d)=P_n(i+d)-P_n(i)=k.
$$

### Results

Fix a twice continuously differentiable real function $f$ on $[0,1]$ with $0\le f'\le1$.

**Smooth strictly curved paths.** Suppose $f''$ is nowhere zero. If $w_n$ consists of the successive differences of $\lfloor n f(i/n)+c_n\rfloor$ with arbitrary real shifts $c_n$, then

$$
\lim_{n\to\infty}T(w_n)/n=1.
$$

**Paths inside a strip.** More generally suppose that for some $1\le B<2$ and some shifts $u_n$ we have

$$
0\le P_n(i)-n f(i/n)-u_n\le B
\qquad (0\le i\le n).
\tag{1}
$$

Let $L$ be the total length of the open set $\{t\in(0,1): f''(t)\ne0\}$. Suppose that for each slope $s$ there are at most $m$ points of this set at which $f'(t)=s$, where $m$ is a positive integer. Then

$$
\liminf_{n\to\infty}T(w_n)/n\ \ge\ \frac{(2-B)L}{m}.
\tag{2}
$$

For $L=1$ this exceeds $1/4$ whenever $B<2-m/4$. Exact floors satisfy (1) with $B=1$, so up to three regular preimages per slope are allowed in this last conclusion. The result also applies to words with arbitrary fluctuations inside the stated strip. The profile and width are fixed as $n$ grows.

## Lower bound

Take a closed interval $I=[p,q]$ of positive length contained in the set where $f''\ne0$, and put

$$
C=\max_{t\in I}|f''(t)|,\qquad
\Delta=|f'(q)-f'(p)|>0.
$$

We count types with slope $k/d$ in the interior of $f'(I)$. Put $V=2-B$ and $R=\sqrt{2nV/C}$. For each integer $1\le d\le R-8\sqrt{R/V}$ set

$$
u=V(1-d/R),\qquad K=\lfloor uR/(4V)\rfloor,\qquad H=\lceil4/u\rceil.
$$

Then $0<u\le1$ and $u^2R/V\ge64$, so $K\ge8/u$ and $K\ge uR/(8V)$. Apply the rotation estimate in [A268084Parabola.md](A268084Parabola.md). After excluding at most

$$
4Hd/K+H(H+3)/2=O(u^{-2})
$$

integers $0\le k\le d$, each remaining slope $s=k/d$ has the following property. In any block of $K$ consecutive integers there is an index $i$ with $0<\{si+h\}<u/2$, for any prescribed real $h$.

Take a remaining slope in the image under $f'$ of $[p+(d+K)/n,q-(d+K)/n]$. This interval is nonempty for sufficiently large $n$, since $d+K\le R$. There is a unique $t$ there with $f'(t)=s$. On $nI$ let $\ell(x)$ be the tangent to $g(x)=n f(x/n)+u_n$ at $nt$. Then

$$
|g(x)-\ell(x)|\le \frac{C}{2n}(x-nt)^2,
$$

and the sign of the remainder is constant by convexity or concavity. For $i$ in the block of $K$ integers starting at $\lfloor nt\rfloor$, all three points $x=i-d,i,i+d$ lie in $nI$. The absolute remainder at these points is bounded by

$$
E=\frac{C}{2n}(d+K)^2
\le V(1-3u/(4V))^2\le V-3u/4.
$$

Consequently, by (1), all three differences $P_n(x)-\ell(x)$ lie in one fixed interval $[a,a+W]$. Use $a=0$ for the convex case and $a=-E$ for the concave case, with $W=B+E\le 2-3u/4$ in both cases.

An interval $[y,y+W]$ with fractional part $0<\{y\}<u/2$ contains exactly one integer since $1\le W\le2-3u/4$. Choose $i$ in the block so that $\{\ell(i)+a\}$ falls in this open range, using the rotation estimate with $h=\ell(0)+a$ where the tangent line is extended to zero. The intervals with starting points $\ell(i-d)+a$, $\ell(i)+a$, $\ell(i+d)+a$ differ by the integer translates $-k,0,k$. Their unique integers must be $P_n(i-d),P_n(i),P_n(i+d)$. This proves the claimed occurrence.

The slope range used for each $d$ has length at least $\Delta-2C(d+K)/n$. Thus before excluding the exceptional rotations there are at least $\Delta d-2Cd(d+K)/n-1\ge\Delta d-5$ possible integers $k$. The total exclusion cost is $O_B(R^{3/2})$ since

$$
\sum_{1\le d\le R-8\sqrt{R/V}} u^{-2}
=\frac{R^2}{V^2}\sum_{1\le d\le R-8\sqrt{R/V}}(R-d)^{-2}
\le\frac{R^2}{V^2(8\sqrt{R/V}-1)}
$$

for sufficiently large $R$, by comparison with the integral of $x^{-2}$. Omitting $O_B(\sqrt R)$ lengths near $R$ also costs $O_B(R^{3/2})$ in the sum of $\Delta d$. We have proved that the number $T_I$ of types with slope in the interior of $f'(I)$ satisfies

$$
T_I(w_n)\ge\Delta R^2/2-O_B(R^{3/2})
=\frac{n(2-B)\Delta}{C}-O_{I,B,f}(n^{3/4}).
$$

For any $\epsilon>0$ choose finitely many closed subintervals of the open set $f''\ne0$ with disjoint interiors and total length at least $L-\epsilon$. This is possible by taking compact subintervals of finitely many connected components. Subdivide them so that on every piece $I$ the ratio of the minimum to the maximum of $|f''|$ is at least $1-\epsilon$, using continuity and the positive minimum on the chosen finite union. On each piece $\Delta/C\ge (1-\epsilon)|I|$. Each type is counted by at most $m$ pieces because the preimages in their interiors are distinct. Summing and letting $\epsilon$ decrease to zero proves (2).

## Upper bound for exact floors with nowhere vanishing curvature

Under these hypotheses $|f''|$ has a positive global minimum $c_0$ and $f''$ has constant sign. For a square of half-length $d$, the second difference of the floored values vanishes. The absolute second difference of $n f(x/n)+c_n$ at $i-d,i,i+d$ is strictly less than 2, since each rounding error lies in $[0,1)$. It is at least $c_0 d^2/n$ by the second derivative bound. Hence $d<\sqrt{2n/c_0}$.

Partition $[0,1]$ into finitely many intervals $I$. For each choose a slightly enlarged interval $J$ inside $[0,1]$ containing a relative neighbourhood of $I$. For sufficiently large $n$ every square with $i/n\in I$ has all three normalized positions in $J$. Put $c_J=\min_J |f''|$ and $\Delta_J=\max_J f'-\min_J f'$. The preceding second difference bound gives $d<\sqrt{2n/c_J}$. By the mean value theorem and the rounding error, $k$ lies between $d\min_J f'-1$ and $d\max_J f'+1$. Summing at most $d\Delta_J+3$ choices over $d$ gives at most $n\Delta_J/c_J+O_J(\sqrt n)$ types for this interval.

Take the upper limit after dividing by $n$, and then shrink each $J$ down to $I$. The resulting upper bound is $\sum_I \Delta_I/c_I$. As the mesh tends to zero, uniform continuity of $|f''|$ and its positive minimum make this sum tend to $\sum_I |I|=1$. The lower bound (2) with $B=1,L=1,m=1$ gives the matching limit. For exact floors the shift $u_n=c_n-P_0-1$ works in (1), where $P_0=\lfloor n f(0)+c_n\rfloor$ is the subtracted initial floor.

## Appendix. Additional types at larger scales

### Sign changes and four preimages

In (2) suppose $L=1$ and $f''$ takes both signs. Then the inequality in (2) is **strict**. In particular for exact floors with $L=1$ and at most four regular preimages per slope, the lower limit exceeds $1/4$. If $f''$ has a fixed weak sign instead, the same conclusion holds since $f'$ is monotone and one can take $m=1$.

First, $Z=\{x:f'(x)\in\{0,1\}\}$ is finite. Indeed, the complement of the regular set has measure zero by $L=1$. Its image under the Lipschitz map $f'$ has measure zero as well, by covering it with intervals of arbitrarily small total length. If $m+1$ points have $f'=0$, choose disjoint relative interval neighbourhoods of them. On each, $f'$ takes some positive value since it is not constant on any interval of positive length. A common sufficiently small positive value outside the null image would have $m+1$ regular preimages. The case $f'=1$ is symmetric.

Choose interior points $t_+,t_-$ where $f''$ is respectively positive and negative. For all sufficiently small $h>0$ the expression

$$
D(t,h)=f(t-h)+f(t+h)-2f(t)
$$

has the corresponding strict signs at these points. Choose a closed interval $J=[a,b]$ of positive length among those small $h$, with $a>0$, so all positions $t\pm h$ lie in $(0,1)$ for $t$ between $t_+$ and $t_-$. Also require that no $2h$ with $h\in J$ is a distance between two points of the finite set $Z$. By compactness, at least one of the two slopes $f'(t-h),f'(t+h)$ belongs to $[\epsilon,1-\epsilon]$ for some fixed $\epsilon>0$ at every such $(t,h)$.

Use zero-based letters $w_j=P_n(j+1)-P_n(j)$ and write

$$
E(j,d)=P_n(j-d)+P_n(j+d)-2P_n(j).
$$

Choose a fixed integer $M>2B/\epsilon$. We claim that, for large $n$, every block of $M$ consecutive positive integers $d$ with $d/n\in J$ contains a realized half-length. Suppose all are absent. On the integer centres $j$ between the nearest integers to $nt_+,nt_-$, all these differences are nonzero, and their signs at the two ends are opposite by (1), continuity and the uniform strict signs of $D$ on the compact interval $J$. At each fixed centre, all the signs agree across the block since

$$
E(j,d+1)-E(j,d)=w_{j+d}-w_{j-d-1}.
$$

Thus some consecutive centres $j,j+1$ give the same sign switch for every $d$ in the block. Since

$$
E(j+1,d)-E(j,d)=w_{j-d}-2w_j+w_{j+d},
$$

the switch must be a jump of size two. For an upward jump both flank letters must be ones, and for a downward jump both must be zeros. Consequently the $M$ consecutive positions on each flank form a constant run.

Apply the slope condition at $t=j/n$ and $h$ equal to the smallest $d$ in the block divided by $n$. The switching index $j/n$ may differ from the interval between $t_+$ and $t_-$ by at most $1/n$. Uniform continuity therefore keeps the derivative between $\epsilon/2$ and $1-\epsilon/2$ throughout at least one of the two flank intervals of length $M/n$ for all sufficiently large $n$. Along this interval the increment of $n f$ differs from both $0$ and $M$ by at least $M\epsilon/2>B$. This contradicts (1), which allows a discrepancy of at most $B$ in a difference of two prefix counts.

Dividing the admissible widths into disjoint blocks gives at least $(b-a)n/M-O(1)$ types. They have $d\ge an$. For each fixed finite choice of curved intervals in the proof of (2), the types constructed there have $d=O(\sqrt n)$. Hence the two counts are disjoint for large $n$. Adding them before taking limits improves (2) by the positive constant $(b-a)/M$.

### Affine pieces in a convex or concave profile

Suppose $f$ is convex or concave and the prefixes come from exact floors. Let $A$ be the total length of the maximal open intervals on which $f$ is affine. Then

$$
\liminf_{n\to\infty} T(w_n)/n\ge L+A/4.
$$

To see this, consider a closed subinterval of one such affine interval, of length $\ell>0$ and slope $s$. The contained integer prefix positions furnish $N=n\ell+O(1)$ letters. Every block of $d$ letters there has weight either $\lfloor ds\rfloor$ or $\lceil ds\rceil$. For $s=0$ or $s=1$ the word is constant and all $1\le d\le N/2$ occur. Otherwise, if $d$ is absent, every block of length $2d$ has odd weight because the two half weights differ by one. If $d\ge2$ and $d-1$ is also absent, deleting the first two letters from every $2d$-block leaves another odd weight. Each such pair of deleted letters must therefore consist of equal bits. This makes the first $N-2d+2$ letters constant. A constant block of length $r$ has $r\min(s,1-s)<1$ by the floor formula. Thus for $d$ up to $N/2-O_s(1)$ there are no consecutive misses, giving at least $N/4-O_s(1)$ types.

Select finitely many of the affine intervals and one closed subinterval in each. Drop $d\le n^{2/3}$ at a loss of at most $O(n^{2/3})$ half-lengths per subinterval. Distinct maximal affine intervals have distinct slopes by monotonicity of $f'$. For large $n$ the retained types from different intervals are disjoint since $|k/d-s|<1/d$. They are also disjoint from the types of order $O(\sqrt n)$ obtained for finitely many curved intervals in the proof of (2). Add the bounds, then let the chosen subintervals exhaust the total lengths $A$ and $L$. This proves the result.
