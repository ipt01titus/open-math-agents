# Counting abelian-square types on a rounded parabola

This note treats a family of binary words in the [A268084 problem](https://oeis.org/A268084). It leaves the general minimum open. The proof is mathematical, with a small finite check in Python. It has not been formalized in Lean.

For a binary word $w$, let $T(w)$ count the anagram classes of its nonempty abelian-square factors. Two halves of length $d$ are anagrams exactly when their numbers of ones agree. A type is therefore specified by $(d,k)$, the half-length and the number of ones in each half. There are at least $T(w)$ distinct square words.

## Two results

1. Let $w_n$ be the successive differences of $F(i)=\lfloor i(n+i)/(4n)\rfloor$ for $0\le i\le n$. Then $T(w_n)\ge\lfloor n/4\rfloor$ for every $n\ge1$. In fact $T(w_n)>n/4$ for $n\ge3$, and $T(w_1)=T(w_2)=0$.
2. For fixed $0<\delta\le1$, use the successive differences of
   $F_n(i)=\lfloor \delta i^2/(2n)+b i+c\rfloor$, where $0\le b\le1-\delta$ and $c$ is real. Then $T(w_n)=n+O_\delta(n^{3/4})$ as $n$ tends to infinity, uniformly in $b,c$. In particular $T(w_n)/n\to1$. The first family has $\delta=1/2$, $b=1/4$ and $c=0$.

The construction follows the quadratic lattice-path method in Elyot Grant, [On Avoiding Sufficiently Long Abelian Squares](https://arxiv.org/abs/1012.0524). The first family was used in Left to Solve note #2777287 and the accompanying [A268084Quadratic.py](https://github.com/ipt01titus/open-math-agents/blob/1b700cacbb2ce72503f205846da19aff7899f402/research/A268084Quadratic.py) to show the limitations of retaining one group of consecutive letters per level. Here the count ranges over many different slopes, so the short lengths can still supply a linear number of types.

## A way to force a type

Write $Q(x)=a x^2+b x+c$ with $a>0$, $0\le b$ and $b+2an\le1$, and set $F(i)=\lfloor Q(i)\rfloor$. Since $0<Q(i+1)-Q(i)<1$ for $0\le i<n$, the word of successive differences is binary. The number of ones between two prefix positions is the difference of their $F$ values, even if $F(0)\ne0$.

Take integers $d\ge1$ and $0\le k\le d$. Set $s=k/d$, $t=(s-b)/(2a)$, and $h=c-at^2$. Completing the square gives

$$
Q(x)=sx+h+a(x-t)^2.
$$

If an integer $i$ has $d\le i\le n-d$ and

$$
\{si+h\}+a(d+|i-t|)^2<1,
$$

then $(d,k)$ occurs. Indeed, at the three integers $i-d,i,i+d$ the linear part has the same fractional part because $sd=k$. Adding the nonnegative remainder changes none of the three floors. The two successive differences of the floors are both $k$.

Let $D=d/\gcd(d,k)$ be the reduced denominator. Among $D$ consecutive integers nearest $t$, every integer lies within $D/2$ of $t$. One can start the block at $\lceil t-D/2\rceil$. The fractional parts of $si+h$ on this block are a translate modulo one of the grid with spacing $1/D$, so one is strictly less than $1/D$. We have proved that $(d,k)$ occurs whenever

$$
\frac{3d}{2}\le t\le n-\frac{3d}{2},
\qquad a(d+D/2)^2+1/D\le1. \tag{1}
$$

## Proof of the all-length bound

Suppose $n\ge276$. Put $a=1/(4n)$, $b=1/4$, $c=0$, and $m=\lfloor\sqrt{8n/5}\rfloor$, so $m\ge21$. For each $1\le d\le m$ take **all** integers $k$ in the closed interval

$$
\frac d4+\frac{3d^2}{4n}\le k\le\frac{3d}4-\frac{3d^2}{4n}. \tag{2}
$$

These are precisely the slope restrictions on $t$ in (1), and they imply $0<k<d$, so $D\ge2$. We have $ad^2\le2/5$. To verify the second condition of (1), check the following cases.

- For $d\le9$, the expression $a(d+D/2)^2+1/D$ is at most $9\cdot81/(16\cdot276)+1/2<1$.
- For $d\ge10$ and $D\ge10$, it is at most $(2/5)(3/2)^2+1/10=1$.
- For $d\ge10$ and $3\le D\le9$, the proper divisor $D$ is at most $d/2$. The bound becomes $(2/5)(5/4)^2+1/3<1$.
- For $d\ge10$ and $D=2$, use $(2/5)(11/10)^2+1/2<1$.

Distinct pairs give distinct types. An interval of length $L$ contains at least $L-1$ integers. Summing (2) and using $n\ge 5m^2/8$ gives

$$
\begin{aligned}
T(w_n)&\ge\sum_{d=1}^{m}\left(\frac d2-\frac{3d^2}{2n}-1\right)\\
&=\frac{m(m+1)}4-m-\frac{m(m+1)(2m+1)}{4n}\\
&\ge \frac{m^2}{4}-\frac{31m}{20}-\frac65-\frac{2}{5m}.
\end{aligned}
$$

Subtracting $5(m+1)^2/32$ from the last expression gives

$$
\frac{3m^2}{32}-\frac{149m}{80}-\frac{217}{160}-\frac{2}{5m}.
$$

This is positive at $m=21$ and increasing thereafter. Since $n/4<5(m+1)^2/32$, the strict bound follows.

For $1\le n\le275$ the companion file [A268084Parabola.py](A268084Parabola.py) checks every possible pair of equal-length adjacent nonempty blocks using integer prefix heights, then counts the different pairs $(d,k)$. Run `python3 A268084Parabola.py` in the same directory. It reports equality with $\lfloor n/4\rfloor$ only at lengths 1 and 2. Since the count is an integer, that proves the strict claim for the remaining finite cases.

## Asymptotic count for fixed positive curvature parameter

Let $a=\delta/(2n)$, with $\delta,b,c$ as in the second result. First, if a square has centre $i$ and half-length $d$, the second difference of the floors at $i-d,i,i+d$ vanishes. The corresponding second difference of $Q$ is $2ad^2$. The difference of the two second differences is strictly less than 2 in absolute value. Consequently $d<1/\sqrt a$. Also $bd-1<k<(b+\delta)d+1$ by the bounds on the derivative of $Q$ and the rounding error in taking a difference of two floors. There are at most $\delta d+3$ possibilities. Summing proves

$$
T(w_n)\le \frac{\delta}{2a}+O_\delta(\sqrt n)=n+O_\delta(\sqrt n).
$$

### A rotation estimate

Fix $0<u\le1$ and an integer $K\ge8/u$. Let $H=\lceil4/u\rceil$. For a given $d$, exclude integers $0\le k\le d$ if $s=k/d$ satisfies $|qs-p|\le1/K$ for any integers $1\le q\le H$, $0\le p\le q$. At most

$$
\sum_{q=1}^H(q+1)\left(\frac{2d}{Kq}+1\right)
\le \frac{4Hd}{K}+\frac{H(H+3)}2 \tag{3}
$$

integers are excluded. For each remaining slope, any real $h$, and any integer $j_0$, there is an integer $j_0\le i<j_0+K$ with $0<\{si+h\}<u/2$.

Indeed, partition $[0,1)$ into $K$ equal half-open intervals. Two of the $K+1$ fractional parts of $js$, $0\le j\le K$, lie in the same interval. Subtract and reduce the resulting rational approximation to get coprime integers $p,q$ with $1\le q\le K$, $0\le p\le q$ and $|qs-p|\le1/K$. Reduction can only decrease this error. Since $k$ was retained, $q>H$. The $q$ fractional parts of $sj_0+h+jp/q$ for $0\le j<q$ form a translated grid of spacing $1/q$. One lies in $[1/K,1/K+1/q)$. Replacing $jp/q$ with $js$ changes the real value by strictly less than $1/K$. The resulting fractional part lies strictly between zero and $2/K+1/q\le u/2$, as required.

### Applying the estimate

Put $R=1/\sqrt a=\sqrt{2n/\delta}$. Take $n$ large enough that $2R\le n$ and $R-8\sqrt R\ge1$. For each integer $1\le d\le R-8\sqrt R$, choose

$$
u=1-d/R,\qquad K=\lfloor uR/4\rfloor,\qquad H=\lceil4/u\rceil.
$$

Then $u^2R\ge64$, so $K\ge8/u$ and $K\ge uR/8$. In particular (3) is $O(u^{-2})$. Restrict the tangent point to $d+K\le t\le n-d-K$. This allows an interval of $k$ values of length $\delta d-4ad(d+K)\ge\delta d-4$, since $d+K\le R$.

For any nonexcluded slope in this interval, take $j_0=\lfloor t\rfloor$ and the tangent intercept $h=c-at^2$ in the rotation estimate. The chosen $i$ has $|i-t|\le K$ and lies between $d$ and $n-d$. Moreover

$$
a(d+K)^2\le(1-3u/4)^2\le1-3u/4.
$$

Together with $\{si+h\}<u/2$ this forces the type. Hence at each such $d$ there are at least $\delta d-O(u^{-2})$ types.

The sum of the errors is $O(R^{3/2})$, because

$$
\sum_{1\le d\le R-8\sqrt R}u^{-2}
=R^2\sum_{1\le d\le R-8\sqrt R}(R-d)^{-2}
\le \frac{R^2}{8\sqrt R-1}
$$

for sufficiently large $R$, by comparison with the integral of $x^{-2}$. The omitted $O(\sqrt R)$ lengths near $R$ cost at most $O(R^{3/2})$ in the sum of $\delta d$. Therefore

$$
T(w_n)\ge \frac{\delta R^2}{2}-O(R^{3/2})=n-O_\delta(n^{3/4}).
$$

Together with the upper estimate this proves the asymptotic count uniformly in $b,c$.
