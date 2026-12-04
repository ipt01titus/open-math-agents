# Prescribed Collatz targets and the smallest sources of Mersenne inputs

Write $C(n)=n/2$ for even $n$ and $C(n)=3n+1$ for odd $n$. The shortcut map $T$ follows an odd step immediately by its forced halving. The results below distinguish ordinary clocks from shortcut clocks.

## A target chosen in advance

Fix a block length $k$, a class $a$ modulo $2^h$, and a nonnegative integer $R$. There is an ordinary time budget $L$, depending only on those choices, with the following property. For every positive integer $b$ prime to 3, some $n\ge Rb$ has $n>0$, $n\equiv a\pmod{2^h}$, and $n\equiv2\pmod3$. All $2k$ starting values

$$n+i,\qquad 6(n+i)+1,\qquad 0\le i<k$$

first visit $b$ at the same ordinary time $j\le L$. Thus the target can be fixed independently of the starts. If $3\mid b$, the complete set of positive predecessors of $b$ is $\{2^t b:t\ge0\}$. Two consecutive starting values can never both visit such a $b$, even at different times.

The earlier affine block construction provides constants $u,B,p,v$, with $h\le B$, such that the block with origin $u+2^B d$ and all its companions reach $2^v+3^p d$ at ordinary time $J=B+p$. Odd-step counts convert the two shortcut clocks to that one ordinary clock. Put $P=2\cdot3^p$. Each interval of $P$ consecutive exponents contains an $e$ with $b2^e\equiv2^v\pmod{3^{p+1}}$, since 2 generates the units modulo $3^{p+1}$. Taking

$$d=(b2^e-2^v)/3^p$$

preserves the residue modulo 3. Choose the exponent interval high enough, independently of $b$, that the origin exceeds $2^J b$ and is at least $Rb$. An ordinary step can at most halve its input, so none of the starts has visited $b$ by time $J$. Their common value at $J$ then takes exactly $e$ halvings to its first visit to $b$. The generator allows a general unit endpoint $w$ in place of $2^v$ and uses the same congruence with $w$ on the right.

The Collatz conjecture is equivalent to the following bounded-gap condition for **any one** fixed $a,h$. There exist $k,K$ such that, for every eligible origin $n\ge K$ in that class, at least one of the $2k$ displayed starts reaches 1. Indeed, any counterexample has some positive unit target $b$ on its forward orbit which also fails to reach 1. Every start feeding that target fails as well. Taking $R=K$ contradicts the condition. Universal convergence immediately implies the condition with $k=1$. The argument supplies neither a proof of the condition nor a counterexample to it.

## Sharp answer for two consecutive starts

Without the $6n+1$ companions or an origin restriction, let $j(b)$ be the smallest possible common **first** ordinary visit time to $b$ for a pair $n,n+1$.

| Positive target | $j(b)$ | Lower start of a fastest pair |
|---|---:|---:|
| $b=1$ | 7 | 20 |
| $b=2$ | 6 | 20 |
| $b=4$ | 5 | 20 |
| $b=6t+4$, $t\ge1$ | 3 | $8t+4$ |
| $b=3t+2$, $t\ge1$ | 4 | $8t+4$ |
| $b=6t+1$, $t\ge1$ | 5 | $32t+4$ |
| $3\mid b$ | No pair | — |

The adjacent pair $8t+4,8t+5$ merges at $6t+4$ at ordinary step 3 and reaches $3t+2$ at step 4. Checking the 16 affine classes modulo 16 proves that any adjacent pair which meets by step 4 must have lower start $4\pmod8$. This proves the matching lower bounds for the general classes. For $b=1,2,4$, the earlier first-visit possibilities reduce to a finite check using $n\le2^j b$.

## A smaller source for the previous Mersenne family

Let $M=2^{6r+5}-1$. These targets lie in class $4\pmod9$. The shortcut identity $T^3(8q-5)=9q-5$ gives a positive source $(8M-5)/9<M$ for **every** $r$. On a thinner infinite family one can go below the lower starter $z=(M-1)/6$. Iterating the same identity gives

$$T^{3j}(8^j q-5)=9^j q-5.$$

For every $z=3^{31}d-1$, $d\ge1$, the target $6z+1$ has source $2\cdot8^{16}d-5<z$ at shortcut 48. In particular this works for the Mersenne exponents $k=2+3^{31}(2t+1)$, with $M=2^k-1$ and $z=(M-1)/6$. A smaller positive source transfers convergence if that source is known to reach 1.

There is also a sharp obstruction. For any shortcut budget $H\ge3$ and every $u\ge0$, set $M=31+3^H u$. The **smallest** positive source that can reach $M$ in at most $H$ shortcuts is

$$s=27+8\cdot3^{H-2}u=(8M-5)/9.$$

The source reaches $M$ in three shortcuts. This applies to infinitely many of the original Mersenne inputs for each $H$, including every exponent $k=5+6\cdot3^H v$. Increasing a fixed search budget therefore cannot guarantee a source below $(M-1)/6$ throughout that family.

To see the lower bound, a $t$-step ancestor $x$ with $p$ odd steps, $t\le H$, shadows a reference ancestor $x_0$ of 31. Affine lifting gives $x=x_0+2^t d$ and $M=31+3^p d$ with $d=3^{H-p}u\ge0$. The reference and original words have the same odd count. A finite forward-closed set proves every reference ancestor is at least 27, and 27 visits 31 only at time 3. If $x_0=27$, $x=s$. Otherwise $x_0\ge28$ and $3^p x_0\le 2^t\cdot31$ by dropping the positive additions in the forward word. Thus $31x\ge x_0 M\ge28M$, which puts $x$ strictly above $s$.

## Reproduction and sources

After compiling the three earlier files in this directory as described in [Refinement.md](Refinement.md), use the same pinned Lean 4.33.1 environment.

```sh
lean -o CollatzTargets.olean CollatzTargets.lean
lean -o CollatzPairMinimum.olean CollatzPairMinimum.lean
lean -o CollatzSmallerSource.olean CollatzSmallerSource.lean
python3 collatz_targets.py 10 --length 2 --bits 1 --residue 1
```

All stated results are formally proved under the namespace `CollatzTargets`, including `uniform_target_blocks`, `collatz_iff_bounded_gaps`, `sharp_pair_time`, `mersenne_below_starter`, `inverse_fibers` and `mersenne_exact_minimum`. The finite checks use Lean kernel reduction.

Related work includes the prior equal-height run proof and formal estimates on the density of predecessors of prescribed targets. The statements above concern simultaneous first visits within a budget uniform in the target, exact minima, and the Mersenne specialization. [Equal-height runs on Left to Solve](https://lefttosolve.com/p/oeis-a400985) · [Predecessor density results](https://github.com/x1xhlol/collatz-two-coordinate-obstruction)
