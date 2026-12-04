# Simultaneous Collatz convergence in prescribed binary classes

Use the shortcut map $T(n)=n/2$ for even $n$ and $T(n)=(3n+1)/2$ for odd $n$. An odd shortcut consists of two ordinary Collatz steps.

## Convergent blocks

Fix a positive length $k$, a residue $a$ modulo $2^h$, and any lower bound $K$. There exists $x\ge K$, with $x>0$, $x\equiv a\pmod{2^h}$ and $x\equiv2\pmod3$, such that each of

$$x+i,\qquad 6(x+i)+1,\qquad 0\le i<k$$

reaches 1. More precisely, a clock $B$ can be chosen from $k,h,a$ before $K$ is specified. The first group reaches a common power $2^e$ at clock $B$, and the second group reaches the same power at clock $B+1$. The exponent may vary with the chosen start. For example, 2360 through 2364 reach 8 at clock 37. Their five companions reach 8 at clock 38. These clocks count shortcuts. In ordinary Collatz steps, the first hitting time of 1 is identical for all $2k$ numbers. In the example it is exactly 58.

The theorem supplies start values within any specified class. A previously specified individual start can lie outside every successful refinement constructed for it. In particular this gives no proof of the universal Collatz conjecture.

### How to construct the starts

1. After $B$ shortcuts, varying a start $y$ by $2^B n$ changes the endpoint by exactly $3^p n$, where $p$ counts the odd inputs during those $B$ steps.
2. Consider two affine trajectories whose coefficients in $n$ are powers of 3. Orient them as $z$ and $3^s z+c$. A prescribed binary class of $z$ pulls back to a binary class of $n$ because the coefficient of $n$ is odd. If $s>0$ and $c$ is odd, take $z$ odd. Then its partner is even, and after one step the new relation has exponent $s-1$ and offset $(c-3^{s-1})/2$. Halve a nonzero even offset using two even inputs. At zero offset use two odd inputs to produce a nonzero offset.
3. At equal slopes, halve an even gap. For an odd gap $c\equiv1\pmod4$, choose $z\equiv1\pmod4$ to get the smaller gap $(3c+1)/4$ after two steps. For $c\equiv3\pmod4$, choose $z\equiv2\pmod4$ and get $(3c-1)/4$. For gaps $1$ and $-1$ use the pair $4,5$ in either order. The trajectories meet after three steps uniformly on the classes modulo 8.
4. Repeat for any finite list of forms $3^s x+c$. Once two trajectories meet, they remain equal under further iteration. For the block theorem, use the forms $x+i$ and $9x+9i+2$, since $T(6(x+i)+1)=9x+9i+2$.
5. On the final binary class choose a seed $y\ge K$ with $y\equiv2\pmod3$. Then $b=T^B(y)$ is a unit modulo 3. Powers of 2 attain every unit modulo $3^{p+1}$, as follows by lifting one ternary digit at a time from $v_3(4^{3^j}-1)=j+1$. Choose $e$ arbitrarily large with $2^e\equiv b\pmod{3^{p+1}}$. The start

   $$x=y+2^B\frac{2^e-b}{3^p}$$

   retains both prescribed residues and sends all trajectories to $2^e$ at the stated clocks. Increasing $e$ by $2\cdot3^p$ gives another member of the family.
6. Compare the equality on the binary class at $x$ and $x+2^B$. For the companion $3^s x+c$, its odd-step count is the reference odd-step count $p$ minus $s$. Thus the ordinary time to the common power is $B+p$ for every $x+i$. For $6(x+i)+1$, two ordinary steps lead to $9(x+i)+2$, whose odd-step count is $p-2$. The ordinary meeting time is again $B+p$. Choose $e\ge3$. A trajectory that has already hit 1 stays in $\{1,2,4\}$, so it could not subsequently hit $2^e$. Exactly $e$ halvings from the meeting give the first visit to 1.

## Consecutive exponents

Write $X_r=3^{6r+5}-1$. The preceding affine construction with $X_{r+1}=729X_r+728$ can be pulled back to the exponent because $v_2(729^{2^m}-1)=m+3$. For each lower-index class $r=f\pmod{2^m}$ there is a subprogression on which $X_r$ and $X_{r+1}$ meet at a common clock. This implies transfer of convergence from $2^{6r+5}-1$ to $2^{6(r+1)+5}-1$ there.

For a specific index the same-clock conclusion can fail forever. At $r=0$, the two terminals are 242 and 177146. At clock 89 their values are 2 and 1. They alternate in opposite phases thereafter, and any earlier equality would have persisted through clock 89. Both terminals individually reach 1.

For every $H$ one can select such a subprogression on which $X_{r+1}$ misses **every** $3^e-1$ with $0<e<6(r+1)+5$ through all independent clocks $i,j\le H$. Use $r+2\equiv0\pmod{2^{4H}}$ and the earlier theorem on exceptional exponents. A concrete example is $r=65534\pmod{2^{21}}$. Every such pair meets by clock 24, while the separation theorem applies through clock 4.

### Size of the clock for refining an index class

Let $W(m)$ be the maximum, over the $2^m$ lower-index classes, of the least clock for which a whole binary subprogression has synchronized consecutive terminals. The following estimates are a paper proof for the explicit algorithm in `collatz_refine.py`. The qualitative results above, the delay at every $H$ and the clock-24 example are separately formalized in Lean.

$$\lfloor m/4\rfloor+1\ \le\ W(m)\ \le\ 30m+270.$$

For the lower bound choose $r=-2\pmod{2^m}$ and apply the separation result with $H=\lfloor m/4\rfloor$. For the upper bound put $h=m+3$ and take $0\le a<2^h$ representing $X_r$. The two starting representatives are $a$ and $729a+728<729\cdot2^h$. Each shortcut at most doubles a nonnegative input. Both endpoints after $h$ steps are smaller than $2^{2h+10}$. Their slope exponents differ by some $s\le h+6$, so the oriented offset initially satisfies $|c|<3^s2^{2h+10}$.

At slope level $j>0$, put $D=3^j$ and $L=v_2(D-1)$. If $2^{L+1}$ divides $c$, take one simultaneous odd step and then $L-1$ simultaneous even steps. The resulting offset $(3c+1-D)/2^L$ is odd. In the other case at most $L$ simultaneous even steps produce an odd offset. The down-step then removes one factor 3. This takes at most $L+1$ shortcuts. In the first case the new absolute offset is at most $(3|c|+D-1)/2^{L+1}+D/6\le |c|+D$. In the second it is at most $|c|/2+D/6$.

For odd $j$, $L=1$. For even $j$, $L=2+v_2(j)$ by factoring the difference of squares, starting with $3^2-1=8$. Thus all down-steps together with their preparatory steps cost at most $4s$, using $\sum_{j=1}^s v_2(j)\le s$. The final absolute gap is below $(2^{2h+10}+2)3^s\le 2^{4h+23}$. At equal slopes, each reduction with $|c|\ge2$ contracts $|c|-1$ by a factor at most $3/4$ at a cost of at most two shortcuts. Three such reductions more than halve the excess. This stage therefore costs at most $6(4h+24)+3$, including a possible final gap of size 1. Adding the first $h$ steps gives at most $29h+171\le30m+270$.

## Reproduction

Use the project's pinned Lean 4.33.1 and Mathlib environment. From this directory, prepend the current directory to the Lean search path. For example, inside a shell started by `lake env bash` in the pinned workspace, run the following commands after changing to this directory.

```sh
export LEAN_PATH=".:$LEAN_PATH"
lean -o CollatzClockObstruction.olean CollatzClockObstruction.lean
lean -o CollatzRefinement.olean CollatzRefinement.lean
lean -o CollatzSimultaneous.olean CollatzSimultaneous.lean
python3 collatz_refine.py 16 -2
python3 collatz_blocks.py 3 2 3
```

The formal statements include `every_prefix`, `transfer_in_every_prefix`, `delayed_classes`, `clock_24`, `finite_powers`, `block_powers`, `ordinary_block`, `five_example`, `equal_stopping_times`, `five_first_times` and `first_pair_never_sync` in the namespace `CollatzRefinement`. The Python tools return an exponent progression or an explicit infinite family of convergent blocks. The latter keeps large powers symbolic.

### Related literature

Omar Javier Said Duran previously proved the arbitrary-length equal-height run theorem. Left to Solve already accepted a port of that result for OEIS A400985. The statements above simultaneously prescribe the low bits and include the $6n+1$ companions. The application to consecutive exponents uses an additional lift by powers of 729 and the earlier clock obstruction. [Said Duran](https://doi.org/10.5281/zenodo.23003526) · [A400985 proof](https://github.com/lefttosolve2/open-math-agents/pull/133535)

The affine-pair transitions and linear absorption bounds also have prior treatments. They are rederived above for the executable bound on $W(m)$. [Linear absorbing words and protected smaller-source certificates for Collatz](https://rstation.ai/problems/collatz/papers/81)

For earlier work on runs of equal heights and stopping times, see Guo-Gang Gao, *On consecutive numbers of the same height in the Collatz problem*, Discrete Mathematics 112 (1993), 261–267. [DOI](https://doi.org/10.1016/0012-365X(93)90240-T)

For probabilistic bounds on coalescence with balanced branch counts, see Aleksandar Petojević and Shunya Tamura, *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps* (2026). The elementary constructions here do not depend on these estimates. [Preprint](https://arxiv.org/abs/2611.39424)
