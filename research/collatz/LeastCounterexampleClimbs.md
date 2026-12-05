# Smaller sources before the first descent

A least positive counterexample to Collatz would have to avoid the forward orbit of every smaller positive integer. If the trajectories of $x<n$ and $n$ meet, convergence of $x$ implies convergence of $n$. This gives strong induction a way to handle an input whose own orbit has yet to drop below it. The comparison can use different clocks on the two trajectories.

Write $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. An odd shortcut costs two ordinary Collatz steps. Write $N_k(m)=2^k m-1$ with $m$ positive and odd. Its first $k$ shortcuts are odd and have endpoint $3^k m-1$.

## Bounded gaps along every fixed cofactor

Fix a run length $R$ and a binary precision $g$. There is an integer $P=P(R,g)$ such that for **every** odd $m>0$ and **every** exponent cutoff $F$, one can choose $K\in[F,F+P]$ with $K\equiv F\pmod {2^g}$ and a single $B\le P$ such that

$$
T^{K+s+B}(N_{K+s}(m))=T^{K+B}(N_K(m))\qquad(0\le s\le R).
$$

For every $s$, all values up to this meeting are at least $N_{K+s}(m)$ on that trajectory. Thus the $R$ higher starts are excluded as least counterexamples by the same smaller start. The top one can use a source strictly below $N_{K+R}(m)/2^R$ when $R>0$. The bound on gaps is in the exponent with the cofactor held fixed, and the bound is uniform across cofactors.

**Proof.** After the climbs the $R+1$ endpoints have the form $3^s b-1$ for $b=3^K m$. The earlier simultaneous affine-prefix theorem produces, inside any prescribed binary class of $b$, a smaller class on which all these endpoints coincide after a common clock $B$. As $K$ advances by $6\cdot2^g$, multiplication by $729^{2^g}$ visits every lift of its initial odd value modulo $2^{g+3}$. At $t$ more bits, fewer than $2^t$ such advances suffice. Taking the maximum over the $2^{g+3}$ possible initial classes makes the bounds uniform in $m$ and $F$. We choose $K\ge2B+2$. Then the top of each climb is at least $2^B$ times its start, and $B$ shortcuts can reduce a value by at most that factor. See `exponent_blocks` and `excluded_exponent_runs`.

## Why early searches miss a smaller source

Suppose $2^j\mid n+1$, $0\le x<n$, and $T^t(x)=T^j(n)$. Let $p$ count the odd shortcuts from $x$ up to the meeting. For an individual input, with no bound on $t$,

$$
n\equiv0\text{ or }1\pmod {3^h}\quad\Longrightarrow\quad p\ge j+h+1.
$$

The formal proof works by removing the high ternary digits. If $n=r+3^h u$ and $p\le j+h$, the comparison forces a nonnegative integer $z<r$ with $p\le j+\operatorname{odds}(t-j,z)$. It uses the affine error bound
$0\le2^t(T^t(x)+1)-3^p(x+1)<3^t$. For $r=0$ the interval for $z$ is empty. For $r=1$ the only possible $z$ is 0, whose orbit has no odd step. The $h=0$ case already requires $p>j$. See `smaller_shadow`, `climb_surplus` and `unit_climb_surplus`.

There is a second obstruction without a ternary restriction. For $k\ge2$, consider a prefix of $k$ odd shortcuts, one even shortcut, and $\ell$ further odd shortcuts. Every smaller input that reaches its endpoint must use **more than $k+\ell$ odd shortcuts**. In the coordinate $x+1$ odd shortcuts are exact multiplications by $3/2$. If the comparison word has an even shortcut, the largest possible endpoint for $p$ odd steps is bounded by $(3/2)^p(x/2+1)-1$. If its word is entirely odd, divisibility of the common endpoint plus one by $3^t$ forces $t\le\ell$, which again rules out a smaller input. See `one_even_surplus`.

At the second shortcut after the initial summit, a smaller source spending at most as many odd steps as the original exists **if and only if** $3^k m\equiv1\pmod4$. On the successful half of the odd cofactor classes, $N_{k-1}(m)$ works. Indeed, write $3^{k-1}m=4v+3$. The high summit is $12v+8$ and the low one is $4v+2$. Both reach $3v+2$ in two shortcuts. In the other half the prefix is $k$ odd, one even, one odd, and the second obstruction applies. See `first_two_decision`.

## A finite sieve and the remaining task

For $k\ge4$ put $v=3^{k-3}m$. Compare the three summits $27v-1$, $9v-1$ and $v-1$. An equality at $t$ shortcuts holds throughout a binary class if the representative endpoints agree and the powers of 3 in their affine slopes match. Testing $t\le14$ gives 73 disjoint classes covering 4,427 of the 8,192 possible **odd** residues of $v$ modulo 16,384. Multiplication by $3^{k-3}$ permutes odd residues, so the count also holds for $m$ at each fixed $k$. The certificate verifies every affine equality, disjointness and the sum of the class sizes. The remaining 3,765 classes are the ones this particular test leaves open.

The Lean theorem `iff_remaining` proves that ordinary Collatz convergence for all positive integers is equivalent to convergence in these two remaining families.

- For $k=2,3$, prove convergence of $N_k(m)$ on the half with $3^k m\equiv3\pmod4$.
- For $k\ge4$, prove convergence of $N_k(m)$ when $v$ belongs to the 3,765 unselected classes.

The proof disposes of even inputs and $n\equiv1\pmod4$ by direct descent, and of each selected class by strong induction on the original integer. No convergence proof is known here for all of the remaining inputs. The proportion above describes one finite sieve.

## Concrete trajectories

For **every** $j\ge0$, let $k=2047+4096j$. Then $2^k-1$ shares a future with $2^{k-3}-1$. Each takes 14 shortcuts beyond its own summit. Up to the meeting the higher trajectory stays at or above $2^k-1$. Here $3^{k-3}\equiv10417\pmod{16384}$. At the representative, $27\cdot10417-1$ and $10417-1$ both reach 155 in 14 shortcuts, with two and five odd inputs respectively. Those counts extend the equality to the entire class.

For $j=0$ the exact first visits to 1 occur at ordinary steps **27,447** and **27,444** for the higher and lower start respectively. For a smaller decimal example the ordinary trajectories from **8,186,207,666,175** and **1,023,275,958,271** meet at **2,910,160,063,436,690**, at steps 82 and 79. Both are kernel-replayed examples. A common future alone transfers convergence conditionally for the entire infinite progression.

## Verification and related work

Use the pinned Lean 4.33.1 environment. Compile the sources in the order below.

```sh
for f in CollatzClockObstruction CollatzRefinement CollatzSimultaneous CollatzTargets CollatzSmallerSource CollatzLeastClimb CollatzSecondClimb CollatzExponentBlocks CollatzClimbSieve CollatzLeastResidual CollatzMersenne2047; do
  lean -o "$f.olean" "$f.lean" || exit 1
done
python3 collatz_climb_sieve.py --depth 14 --list
```

The Python search regenerates the dyadic classes. All theorem proofs and finite trajectory checks use Lean's kernel. The project already discusses before-descent common futures and Mersenne comparisons. The rStation literature gives density estimates for contracting inverse words and an almost-all-exponents result at fixed cofactor for the neighboring exponent. The results here quantify individual odd-step costs and construct simultaneous bounded-gap exponent blocks uniformly in the cofactor; no priority claim is made. [Related smaller-source results and references](https://rstation.ai/problems/collatz/papers/100) · [Earlier project results](RelativeWindows.md) · [Collatz root statement](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture)
