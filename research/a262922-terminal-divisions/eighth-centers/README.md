# Eighths, nonzero signed paths and repeated intervals for A262922

Research by @ipt01titus with OpenAI Codex, 15 December 2026.

**Partial results.** The full [OEIS conjecture](https://oeis.org/A262922) remains open. Here $R$ denotes the additive parameter. All exclusions allow every positive starting value, every transient length and every positive period.

1. The integer-center test of [the preceding note](../dyadic-alignment/README.md) excludes the further interval $10\,000\,001\le R\le12\,000\,000$. See Section 7 for the replay.
2. Write $L=\operatorname{lcm}(1,2,\ldots,576000)$. For every integer $n\ge1$ **all** the offsets
   $$
   R=nL+a,\qquad -20000\le a\le20000,\quad a\notin\{2,3\}
   $$
   are excluded. This gives intervals of 20,002 and 19,997 consecutive offsets next to every positive multiple of the same $L$. It does not assert anything about the rest of each period of length $L$.
3. For $a=0$ we can use $L_0=\operatorname{lcm}(1,\ldots,1949)$ instead. In particular **$R=n!$ is excluded for all $n\ge1949$**. A finite transition certificate for this case is checked by the Lean kernel.
4. There is a limitation on any attempt to finish with short windows of this type. For all sufficiently large $X$, at least a constant times $X/(\log X)^2$ even parameters in $[X,2X)$ pass every eighth-center test on $|j|\le X^{1/5}/32$. This gives local paths only. See Section 6.

The main change from integer centers is the use of an odd numerator over eight. The scaled offset avoids $0$ and $\pm1$. This prevents any zero of the signed path. Thus for **every** bounded window, including those crossing its sign change, all the necessary gcd tests reduce to congruences in $R$ with a fixed modulus. The method builds on the dyadic centers of @0thomas (Left to Solve notes 2490391, 2491222, 2492645, 2496344 and 2499052), the signed prime windows of @CleitinBala (2385892), and the [previous calculation](../dyadic-alignment/README.md) (2679540).

## 1. Setup

Use the input $x_m$ at modulus $m$, so $x_2$ is the starting value. With $g_m=\gcd(x_m,m)$ the next value is $x_m+m+R$ if $g_m=1$ and $x_m/g_m$ otherwise. Suppose the second differences of a positive stride $T$ vanish eventually. Put
$$
 s_m=(x_{m+T}-x_m)/T,\qquad w_m=(m+R-1)s_m-x_m .
$$
The [positive-slope case](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H1.lean) is covered by the [existing reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.lean). An all-flat orbit could never add and could not indefinitely divide positive integers. Consider a mixed affine tail.

Here and below we use the elementary [lane facts](../bounded-prime-count/README.md) on sufficiently late inputs. Each residue is affine with nonnegative slope whose reduced denominator $q_m$ divides $T$. When $x_m=m s_m$ the output eventually equals the reduced numerator of $s_m$, and has slope zero. This is a reset and $q_m\mid m$. Otherwise all gcds on the translates divide the same nonzero integer $q_m(x_m-m s_m)$. One of the finitely many update formulas holds infinitely often, so agrees identically with the affine output. Different formulas have different values on positive inputs. Thus the ordinary gcd is fixed on the translates and divides both $T$ and $Ts_m$. The ordinary updates are
$$
 (s,w)\longmapsto(s+1,w+s)\quad\text{or}\quad(s/g,(w+s)/g).
$$
Reduced denominators increase by divisibility up to the next reset. Resets occur in every period.

An even-start triple cannot consist solely of additions, since the two even moduli would have odd inputs differing by an odd number. Thus there are at most three consecutive additions. Starting from a flat output this gives $s<6$ by the intervening halvings or stronger divisions. Also $w-5s<6$ is preserved by the updates since $s<5$ before an addition. Hence $w<36$. As detailed in [Section 1 of the previous note](../dyadic-alignment/README.md), the last $R-6$ steps before a reset must divide ordinarily, giving $6q_m\ge 2^{R-6}$ at every reset. Briefly, rewind the identity $x_m=m s_m$ with positive slope. An addition at $m-k$ would give $w-5s=(R-6-k)s+R-k\ge6$ for $1\le k\le R-6$.

## 2. A center at a fraction of a unit

For the new test take $R\ge10000$, $r\in\{3,5\}$, $0<|C|\le 7$ and $3\nmid C$. Choose an arbitrarily late integer $B$ such that
$$
 T_{\rm odd}\mid b=8B-r,\qquad 3B\equiv3R+C\pmod{2^N},\qquad N>v_2(T)+100 .
$$
Here $T_{\rm odd}$ is the odd part of $T$, and the conditions are compatible by the Chinese remainder theorem. At $m=B-R+j$ set
$$
 i=8m-b=8(j-R)+r,\qquad t=i+8R=8j+r,
 \qquad y=8x_m-b s_m=(t-8)s_m-8w_m.
$$
On ordinary steps $y$ adds $t$ or divides by $g_m$. Indices $i$ increase by eight. They are always odd with $|i|\ge3$.

At a reset the odd part of $q_m$ divides $i$ and its dyadic part divides $3j+C$, since it divides $m$ and $T$. Neither right side vanishes. Hence
$$
 2^{R-6}\le 6|i|(3|i|+4R).
$$
In particular $|i|>2^{R/3}$ by substitution. Let $-D$ and $J$ be the reset offsets on either side of $i=0$. These bound one ordinary segment, with the input at $J$ included. At the output following $-D$ the potential is greater than $-42D^2$ by the reset numerator bound. Its negative part decreases by at least a factor two every four ordinary steps. Thus $w>-1$ for $-3D/4\le i\le J$.

**No zeros.** If $y=0$, then $8x_m=b s_m$ implies $q_m\mid b$, so $q_m$ is odd. At a reset $y=i s_m\ne0$. At an ordinary zero translate by a nonnegative multiple $kT$ so that $b'=b+8kT$ is divisible by $q_m|i|$. This is possible since $\gcd(8T,q_m|i|)$ divides $T_{\rm odd}$, hence $b$. Both $8(m+kT)=b'+i$ and $8x_{m+kT}=b's_m$ are multiples of $|i|$. Since $i$ is odd, the same holds after removing the factor eight. The fixed gcd is at least $|i|\ge3$. Consequently the next signed value is zero as well. Iteration contradicts the reset at $J$. This argument works even before we know that every denominator near the center is odd.

## 3. Obtaining integral signed values

Use $m_J=(b+J)/8$ and let $z=m_Js_m-x_m=((J-i)/8-R+1)s_m+w_m$. This is an integer throughout the segment because $q_m$ divides the reset denominator. At a division $g_m\mid z$ by integrality of $m_Js_{m+1}$.

On $J/3\le i\le .97J$ we have $z>-1$, hence $z\ge0$. There is an addition between $J/3$ and $J/2$. Otherwise at least $J/48-2$ divisions would leave a slope below $6\cdot 2^{2-J/48}$. At that point the slope must be positive since a zero slope gives $z=-x_m<0$, and its denominator divides $q_{m_J}\le J(3J+4R)$, a contradiction. The addition raises $z$ by $(J-i)/8-R>0$. Thus for $.94J<i\le.97J$,
$$
 0<z<.045J+36.
$$

Take primes $p=i$ in that interval such that $m$ is odd for even $R$ and even for odd $R$. This is one odd residue class modulo 16. The [explicit estimate of Bennett, Martin, O'Bryant and Rechnitzer](https://arxiv.org/abs/1802.00085) gives
$$
 \left|\theta(x;16,a)-x/8\right|<x/(160\log x)\qquad(x\ge8\cdot10^9)
$$
for each odd $a$. Subtract at the two endpoints. Since $\log J>2000$, there are more than $.003J/\log J$ such primes. The odd part of an ordinary gcd divides $i$ because it divides $T$ and $m$. It cannot include $p$ since $0<z<p$.

For even $R$ the prime position therefore adds, forcing an even gcd at one of the two neighboring moduli by parity. For odd $R$ either the prime position has even gcd or it adds, making the input even. The intervening odd modulus preserves parity, which forces an even gcd two steps later. Each even hit accounts for at most three primes. If the denominator were even by $i\le J/2$, every such hit would at least double its power of two. This exceeds $3J+4R$, a contradiction.

Thus throughout the early part of the segment $q_m$ is odd and divides $b$, making $y$ a nonzero integer. Moreover $s,w>0$ for $-16R\le i\le J/2$. To see this, start at the first available $i\ge-D/2$. There $|y|\le 6(D+8R+8)+288$. There must be an addition before $i=-D/4$, since exact divisions cannot keep halving a nonzero integer that long. Immediately after the addition $s\ge1$ and $w>-1$, so the next ordinary step gives $w>0$. Positivity persists.

## 4. A finite condition in a common residue class

On $-12\le j\le12000$, the preceding estimates give
$$
 6\min(t-48,0)-48<y<6\max(t-8,0),\qquad y\ne0 .
$$
Indeed $y=(t-8)s-8w$ and $w<5s+6$. The ordinary divisor divides $y$ since the successor denominator divides $b$. Its odd part is exactly
$$
 f=\gcd(|y|,|i|).
$$
We already know that the odd part divides $i$. Conversely translate $b$ as in Section 2 to a multiple of $q_m f$, using oddness. The translated modulus and input are divisible by $f$, and the ordinary gcd is fixed.

Let $M$ be the dyadic part of $C+3j$. It is the dyadic part of $m$ by the choice of $N$. The possible states are pairs consisting of $y$ and the parity of $x_m$. Use both parities initially and the following rules.

- Try $g=fh$ with $h$ a power of two dividing $M$ and $y$. Require $h>1$ exactly when $M>1$ and the input is even.
- At $g=1$ add $t$ to $y$ and flip the input parity if $R+C+j$ is odd, since $m+R=B+j$.
- Otherwise divide $y$ by $g$. If $h=1$ the input parity is unchanged. For $1<h<M$ the output is odd by maximality of the gcd. At $h=M>1$ try both parities.

If no path survives, the parameter is excluded. On this whole window $|y|<576000$. For every $R\equiv a\bmod L$, $i=t-8R$ can therefore be replaced in the gcd by $t-8a$. This step uses nonvanishing essentially. The input parity update is unchanged too. Negative representatives $a$ are only used in these arithmetic tests.

[small.cpp](small.cpp) searches for one empty window per representative. An output line is $a,r,C,K,E$, testing $-K\le j\le E$. Here is the full count.

| Search limits $(K,E)$ | Remaining in $[-20000,1]$ | Remaining in $[4,20000]$ |
|---|---:|---:|
| $(3,240)$ | 315 | 313 |
| $(8,700)$ | 186 | 177 |
| $(8,2200)$ | 51 | 55 |
| $(12,12000)$ | 0 | 0 |

[replay.cpp](replay.cpp) independently checked all 39,999 representatives. It stores a residue $s\bmod16$ for the slope, possible because its denominator is odd. The relation $y+b s\equiv0\bmod8$ gives the input parity via divisibility by 16, using $b\equiv8(a+C)-r\bmod16$. At a division it enumerates all sixteen successor residues $u$ with $g u\equiv s\bmod16$, checking integrality and the output parity from the new signed value. The replay rejects duplicate or out-of-range representatives and requires complete coverage.

**A smaller modulus at zero.** For $a=0$ use $r=5,C=7$ and $-3\le j\le41$. Then $t=8j+5$ ranges from $-19$ to $333$, and $|y|\le1949$ on every tested input. Thus $L_0$ suffices. [ZeroClass.lean](ZeroClass.lean) checks a separate finite certificate generated by [mkcert.py](mkcert.py). Row $k=j+3$ uses bit $2(y+450)+x$ for parity $x$. The initial mask contains every input. Each successor within the next bounds belongs to the next mask, and the final mask is empty. The dyadic factor is $\gcd(|3k-2|,256)$ since the nonzero argument is at most 130. In this example $B+j$ has the parity of $k$. The theorem checks these finite inclusions via kernel reduction. [Eighths.lean](Eighths.lean) checks nine supporting algebraic and propagation lemmas. The passage from eventual quasi-periodicity to the window is a written proof.

## 5. Why two representatives remain

For $a=2,3$ the test has actual model paths for every choice of $r,C$ on these windows. These are paths in the necessary conditions, not claimed orbits for large $R$.

For $a=2$ take the odd-modulus state $y=t-32$, $x$ odd, and the even-modulus state $y=2(t-24)$, $x$ even. The odd step adds, and the even step divides by two, since $i=t-16$ is odd and both prescribed odd gcds equal one. Neither signed value vanishes. The bounds hold with slope and potential $(1,3)$ and $(2,4)$, respectively.

For $a=3$, choose $B$ modulo 6 by $B\equiv 3+C\bmod 2$ and $3\mid8B-r$. Put $m=B-3+j$. In phases $m=4,5,0,1,2,3\bmod6$ use respectively the pairs
$$
 (s,h)=(4,-2),(2,-3),(3,-3),(1,-2),(2,-1),(3,-1).
$$
Take $x_m=s m+h$ for its parity and $y=s(t-24)+8h$. This is the six-phase example from the OEIS comment. Its divisors are $2,1,3,1,1,1$: directly, $\gcd(x_m,m)=\gcd(h,m)$, and the odd part is $\gcd(y,t-24)$ since $3\mid8B-r$. The updates agree with the listed lines. None of the slopes vanishes modulo eight, so $y\ne0$, and $w=2s-h$ gives the required bounds. One may take a large positive representative of $B$ obeying the center congruence so that all moduli in the window are positive.

The program [controls.py](controls.py) verifies both models over all our center choices. Thus a test restricted to this finite family of windows cannot distinguish these two residue classes from genuine small-offset behavior.

## 6. A polynomial lower bound for necessary window sizes

We give a quantitative variant of the local obstruction in note 2499052. Let $X$ be large. For $\gg X/(\log X)^2$ even $R\in[X,2X)$, **neither $R-4$ nor $R-3$ has an odd prime factor below $X^{1/5}$**. To see this, apply [Franze, Theorem 1, dimension two](https://arxiv.org/pdf/1012.3809#page=2) to the products $(R-4)(R-3)$ for even $R$ in the interval, sieving by odd primes. Here are the hypotheses in the notation of that theorem.

- The number $N$ of terms is $X/2+O(1)$. For squarefree odd $d$ the count divisible by $d$ is $N2^{\omega(d)}/d+O(2^{\omega(d)})$ by the Chinese remainder theorem. The two forbidden residues at each odd prime are distinct.
- For $D=N/\log^{20}N$, the error weighted by $7^{\omega(d)}$ sums to $O(D(1+\log D)^{13})$. Indeed $14^{\omega(d)}\le\tau_{14}(d)$ on this support, and summing the ordered factorizations by their first thirteen factors gives that bound.
- The dimension sum is $2\sum_{2<p<s}(\log p)/p=2\log s+O(1)$ by [Mertens' estimate](https://personal.science.psu.edu/rcv4/CENT.pdf#page=119). The theorem's dimension-two sifting parameter is below 5, so its cutoff is greater than $X^{1/5}$ for sufficiently large $X$.

For each of these $R$, use exactly the two states of Section 5 for $a=2$, now testing with the actual $i=t-8R$. The odd gcd is one whenever $|j|\le X^{1/5}/32$. Indeed an odd prime common to $i$ and $t-32$ divides $R-4$, and an odd prime common to $i$ and $2(t-24)$ divides $R-3$. Both nonzero odd quantities $t-32,t-24$ have magnitude below $X^{1/5}$ there. The parity updates and divisibility at two still work. This gives a path for **every** $r,C$ in the test. The same calculation works in a window where $|i|<X^{1/5}$, using the bound on $i$ instead.

Consequently, a proof relying only on extinction in these windows around $t=0$ cannot use a uniform bound of $o(R^{1/5})$ steps. It would have to exploit longer windows, additional constraints or other locations. This lower bound concerns the proof method only.

## 7. Additional checks and reproduction

**Contiguous range.** [integer_scan.cpp](integer_scan.cpp) and [integer_verify.cpp](integer_verify.cpp) implement the [integer-center argument](../dyadic-alignment/README.md), separately from the eighth-center result. These are the earlier sources with the input limit increased. All bounds in that proof still hold. The largest power of two at most $R-6$ is $2^{23}$ throughout the new interval. The signed integer bounds in this range are below $6(12\,000\,000+20\,000)+50$, and doubling a seed power in the search uses at most $2^{27}$. Products of divisors use 64-bit intermediates.

| Start and limit | Unresolved offsets |
|---|---:|
| $t=-8$ through 120 | 12,707 |
| $t=-32$ through 400 | 1,022 |
| $i=1$ through 400 | 93 |
| $t=-120$ through 4,000 | 15 |
| $i=1$ through 10,000 | 0 |

The second implementation checked all two million distinct offsets, including 1,999,056 negative and 944 positive witnesses.

**Earlier transfer exceptions.** The previous calculation left 543 of its 2,500,000 base offsets outside its infinite lifting argument. [lifts.txt](lifts.txt) supplies eighth-center witnesses for 466 of those base offsets. They work for all $R\ge10000$ congruent to their base $a$ modulo $L$. In fact it suffices to agree in parity and modulo the odd part of $L$, since $i$ is odd. This includes the earlier lifts $R=a+2^k(2^{nW}-1)$, where $k=22$ or $23$ and $W=(30\,000\,000)!$, by Euler's theorem on odd moduli. The other 77 remain outside this particular transfer. All 543 base cases were already excluded directly.

To reproduce use C++17 with assertions enabled, Python 3.9 or later and Lean 4.33.1 with the project's Mathlib. The long lists of witnesses below are generated on demand. [audit.txt](audit.txt) records the local checks. The integer and eighth-center tables are computer-assisted written results. The ten Lean declarations check local steps and the finite zero-class certificate only.

~~~sh
set -e
for f in small replay check_lifts integer_scan integer_verify
do
  c++ -O3 -std=c++17 "$f.cpp" -o "$f"
done
./small -20000 1 > neg
./small 4 20000 > pos
cat neg pos > witnesses.txt
./replay < witnesses.txt
./check_lifts < lifts.txt
python3 controls.py
./integer_scan 10000001 12000000 > range.txt
./integer_verify 10000001 12000000 < range.txt
python3 mkcert.py > reconstructed.lean
cmp ZeroClass.lean reconstructed.lean
lake env lean Eighths.lean
lake env lean ZeroClass.lean
~~~

For the provenance of the 466 supplementary witnesses, regenerate the previous note's distances and run the following. The two inputs are the file produced by its extension checker and this directory's supplementary list.

~~~sh
python3 compare_lifts.py ../dyadic-alignment/distances.txt lifts.txt
~~~

No full proof or disproof of the universal Lean statement is claimed.
