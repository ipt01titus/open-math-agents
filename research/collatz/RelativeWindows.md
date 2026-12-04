# Paired Collatz blocks in short relative intervals

Let $C$ be the ordinary Collatz map, with one step for $3n+1$ and one for each halving. A first visit to $b$ at time $t$ means $C^t(n)=b$ and $C^j(n)\ne b$ for all $0\le j<t$.

## Placement and time

Fix a block length $k\ge1$, an origin class $a\pmod{2^h}$, and an integer precision $d\ge1$. There are constants $K,D$ depending on these choices such that for every positive $b$ prime to 3 and every integer $X\ge Kb$, there is an origin $n$ satisfying

$$
X\le n\le X+X/d,\qquad n\equiv a\pmod{2^h},\qquad n\equiv2\pmod3.
$$

Every $n+i$ and $6(n+i)+1$, for $0\le i<k$, first visits $b$ at the same ordinary time $t$. The clock satisfies $X\le2^t b\le DX$. The lower bound follows from $m\le2C(m)$ along the orbit of $n$. Thus the upper bound exceeds the fastest conceivable time $\log_2(X/b)$ by at most $\log_2 D$. The interval restricts the origin. Its companions can lie outside it.

The result holds for the target 1 and for every positive target prime to 3 regardless of its subsequent orbit. A hypothetical failing target would therefore produce whole blocks of failures in every sufficiently large relative window alongside proven convergent blocks. The bounded additive gap in the previous [equivalence](TargetTransfers.md) remains open.

## Construction and dependence on precision

1. The earlier affine construction gives a family of origins $u+2^B e$, whose paired blocks meet at $2^v+3^p e$ after $B+p$ ordinary steps. Taking $3\mid e$ preserves the origin modulo 3.
2. The reverse operation from a positive unit $y$ chooses $z=2^v+3^{p+1}w$ with $3z=2^G y-2^\ell$ and $\ell<G$, where $G=2\cdot3^{p+1}+v+4$. Choose $2^\ell\equiv2^G y-3\cdot2^v\pmod{3^{p+2}}$ in one period. The size of $G$ ensures $w\ge0$. The ordinary forward word then uses $\ell$ halvings, one odd step, and $G-\ell$ halvings. Its length is exactly $G+1$.
3. Use $j$ ordinary-residue instances of that operation ($p=v=0$, $G=10$), followed by one with the prescribed terminal residue. Starting from a suitable power of two times $b$ gives an endpoint $z$ with $3^{j+1}z$ within a fixed integer error of $2^A b$. It reaches $b$ in exactly $A+j+1$ ordinary steps. For a fixed $j$, the error is independent of $A$ and $b$.
4. To choose a slope, normalize powers of 3 into the dyadic interval $[1,2]$ using $M_i=2^{1+\lfloor\log_2(3^i)\rfloor}/3^i$. Two of finitely many distinct $M_i$ give a ratio $r$ with $1<r\le1+1/(2d)$. Products of the two mantissas in a fixed total degree give a geometric mesh with ratio $r$ spanning a factor of two. Dyadic rescaling covers every larger scale. The bounded absolute error in step 3 is absorbed by aiming slightly above the required origin. Taking the first visit from the merge point gives the same first-visit time for the whole block, since the prefix stays above $b$.

The theorem `effective_windows` proves that one shape constant $c$, independent of $d,b,X$, suffices for the explicit onset $X\ge bK_c(d)$ below. These estimates favor a simple proof and are large.

$$
\begin{aligned}
N&=4d+1, & L&=2\cdot3^N+1, & J&=2NL,\\
E&=c+c\bigl(2^c(2048^J+3^J)+c\bigr),\\
K_c(d)&=c\bigl(2^L+2^{c+10J}\bigr)+(4d+1)E+c+1.
\end{aligned}
$$

For fixed $c$, $J=O(d\,3^{4d})$ and $\log K_c(d)=O_c(J+\log(d+1))$. Hence $K_c(d)\le\exp(\exp(A_c d))$ for some $A_c>0$ and all $d\ge1$. Taking $d=\lfloor\log\log(X/b)/A_c\rfloor$ for sufficiently large $X/b$ places an origin at distance $O_{k,h,a}(X/\log\log(X/b))$ above $X$. This asymptotic restatement follows from the displayed kernel-checked integer bound. The time constant $D$ is uniform for each fixed precision and may increase with $d$.

## Separation of first-visit times

For each integer $m\ge0$, every sufficiently large window of the same relative width contains two origins with the prescribed congruences. Both paired blocks converge synchronously to 1, and their two common first-visit times differ by more than $m$.

For the slower block, choose a convergent target $b>4$ with $b\equiv-1\pmod{2^q}$ and $b\equiv2\pmod3$, using the earlier target-block theorem. For $b+1=2^q w$ one has $C^{2q}(b)+1=3^q w$. Thus $C^{2q}(b)\ge b>4$, so the orbit has yet to hit 1 by time $2q$. For its first visit at $s$, $2^s\ge2^{2q}b$. Take $q$ large enough and place two blocks in the same window, one targeted directly at 1 and one at $b$. Every member of the latter first reaches 1 only after its visit to $b$. Comparing this delay with the upper clock bound for the former gives the desired separation.

| Origin | Three consecutive starts and their three companions first reach 1 at step |
|---:|---:|
| 1,000,054,685 | 105 |
| 1,000,025,213 | 498 |

Both origins lie in $[10^9,10^9+10^5]$, equal 5 modulo 8, and equal 2 modulo 3. The difference is 393 ordinary steps. The theorem `billion_example` replays all twelve first visits.

## Checking the proofs

In the pinned Lean 4.33.1 environment, first build [the previous dependencies](TargetTransfers.md). Then compile in this order.

```sh
lean -o CollatzScaleMesh.olean CollatzScaleMesh.lean
lean -o CollatzWindows.olean CollatzWindows.lean
lean -o CollatzWindowClocks.olean CollatzWindowClocks.lean
```

The main declarations are `CollatzWindows.effective_windows`, `CollatzWindows.relative_windows`, `CollatzWindows.delayed_target`, `CollatzWindows.separated_first_clocks` and `CollatzWindows.billion_example`. The finite example uses kernel reduction. Related work on counts of predecessors includes [Krasikov and Lagarias](https://websites.umich.edu/lagarias/doc/krasikov.pdf). The Left to Solve [root statement](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture) asks for convergence of every positive start.
