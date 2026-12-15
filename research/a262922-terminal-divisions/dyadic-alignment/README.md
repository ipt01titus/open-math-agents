# Signed windows for OEIS A262922 through ten million

Research by @ipt01titus with OpenAI Codex, 15 December 2026.

**Partial result.** For every integer $7\,500\,001\le R\le10\,000\,000$ and every positive starting value there is no eventually affine period. There is no cutoff on the period, transient or starting value. The proof combines a written argument and exhaustive finite computations with two implementations. The [full conjecture](https://lefttosolve.com/p/oeis-a262922) remains open.

The interval starts just beyond the written range reported by @0thomas on the Left to Solve board (note 2499052). The projection and parity obstruction build on that author's notes 2490391, 2491222, 2492645, 2494747 and 2496344. The present computation checks the new interval independently of the earlier finite enumeration. Sections 5 and 6 extend the tests to infinite families. A [separate argument](Alignment.md) bounds the first denominator when a competing earlier alignment exists. The Lean files concern that argument only.

## 1. Recurrence and preliminary bounds

Write $x_m$ for the input at modulus $m$, so $x_2$ is the given starting value. With $g_m=\gcd(x_m,m)$, the next input is $x_m+m+R$ if $g_m=1$ and $x_m/g_m$ otherwise. Suppose the stride-$T$ second differences vanish from some point on, $T>0$. Thus the sequence is eventually affine in each residue class. Set
$$
s_m=(x_{m+T}-x_m)/T,\qquad w_m=(m+R-1)s_m-x_m .
$$
We use the [proved positive-slope case](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H1.lean) with its [reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R1.lean). All slopes are nonnegative by positivity. An all-flat orbit cannot add and cannot keep dividing a positive integer. Hence we need only consider a mixed tail.

Here are the elementary facts from the [lane argument](../bounded-prime-count/README.md). Work sufficiently late throughout. Slopes and $w$ repeat modulo $T$. Write $s=n/q$ in lowest terms, so $q\mid T$. A reset is an input $x_m=m s_m$. Here $q\mid m$ and the output is eventually the constant $n>0$. Otherwise every gcd on the translates divides the fixed nonzero integer $qx_m-mn$. One update formula occurs infinitely often, so agrees identically with the affine output. At positive late inputs no other formula gives that value. Thus the ordinary gcd is fixed and divides $T$ and $Ts_m$. Ordinary slope updates are $s+1$ and $s/g$, respectively. Reduced denominators increase by divisibility up to the next reset. A mixed tail necessarily has resets.

No four successive ordinary steps can all add. The even endpoints of an even-start triple would have odd inputs differing by an odd number. Starting from a flat output, runs of at most three additions separated by divisions imply $s<6$. The ordinary updates of $w$ are $w+s$ and $(w+s)/g$. After a reset $w$ is negative. The inequality $w-5s<6$ is preserved since $s<5$ before an addition and $s<6$ before a division. In particular $w<36$.

The $R-6$ steps before a reset at $m$ must all divide ordinarily. Rewind from $x_m=m s_m$ with positive slope. At $b=m-d$ with $1\le d\le R-6$ a reset cannot give the positive successor slope. An addition would give $x_b=m s_b+d-R$ and $w_b-5s_b=(R-6-d)s_b+R-d\ge6$. A division preserves $x_b=m s_b$. This proves the claim and gives
$$
 6q_m\ge 2^{R-6}
$$
at each reset, since $s_m\ge 1/q_m$.

## 2. Projecting at an odd center

The remaining arguments work for any $R\ge7\,500\,001$. Choose an odd integer $a$ with $3\nmid a$ and $|a|\le4R$. Choose an arbitrarily late odd multiple $B$ of the odd part of $T$, satisfying $3B\equiv a\bmod 2^N$, where $N>v_2(T)+100$. These conditions are compatible by the Chinese remainder theorem. At offset $i$ write $s_i$ for the local slope at $B+i$, and similarly for $w_i,q_i,g_i$. Define
$$
 y_i=x_{B+i}-B s_i=(R+i-1)s_i-w_i.
$$
It adds $R+i$ or divides by the actual gcd on ordinary steps. Write $q_i=d_i u_i$ with $d_i$ odd and $u_i$ a power of two. At any nonzero reset offset $i$ we have $d_i\mid i$ and $u_i\mid 3i+a$, hence
$$
 2^{R-6}\le 6|i|(3|i|+4R).
$$
In particular $|i|>2^{R/3}$ by substitution. Offset $-2$ is ordinary and adds since its gcd divides $T$ and $B-2$. As $y_{-2}>-36$, we have $y_{-1}>0$ and $y_0>0$. This also rules out a reset at zero.

Let $-L$ and $J$ be the nearest negative and positive resets. At $-L+1$ the constant is below $6L(3L+4R)<42L^2$. Throughout $-2R\le i\le J$ we have $s_i>0$ and $w_i>0$. For details, by offset $-\lceil 3L/4\rceil$ the original negative potential has been discounted to magnitude below 1, using a factor of at least two every four steps. Now take a power of two $P$ between $L/4$ and $L/2$. At offset $-P$ the modulus is odd and coprime to $T$, so the step adds. Immediately afterwards $s\ge1$ and $w>-1$, so at the very next step $w$ becomes strictly positive. Positivity of both quantities is then preserved through the reset input.

## 3. Odd denominators on the test window

We show $u_i=1$ through $J/2$ from the preceding reset output. This is the prime argument of board note 2492645 with a narrower interval. At any ordinary step put
$$
 z_i=(B+J)s_i-x_{B+i}=(J-i-R+1)s_i+w_i.
$$
It is integral by denominator transport to the reset. At a division $g_i\mid z_i$ since $s_{i+1}=s_i/g_i$ also has denominator dividing $B+J$. For $.94J<i\le .97J$,
$$
 0<z_i<.36J+36.
$$
For even $R$ use $i=2p$, for odd $R$ use $i=p$, with $p$ prime. Such an ordinary gcd has odd part dividing $i$ since it divides $T$ and $B+i$. It cannot include $p$ since $z_i<p$.

For even $R$, $B+i$ is odd so this step adds. At least one neighbor has even gcd, as the two even moduli would otherwise have odd inputs and the two intervening updates change parity exactly once. For odd $R$, $B+i$ is even. If the gcd is odd the step adds, making the input even. The next update preserves parity, so the step at $i+2$ has even gcd.

There are more than $.01J/\log J$ such primes in either case. Indeed take $b=1$ or $2$ and apply [Dusart, (6.6)](https://arxiv.org/pdf/1002.0442#page=9) at $.97J/b$ and $.94J/b$. The difference of the lower and upper estimates is at least
$$
 \frac{J}{b}\left(\frac{.97}{\log J}-\frac{.94}{\log J-2}\right)>.01J/\log J
$$
since $\log J>1000$. Each even hit accounts for at most three tests. Once the denominator is even, every even hit at least doubles its dyadic part and the other steps cannot decrease it. An even denominator by $J/2$ would therefore give $\log_2 u_J>.01J/(3\log J)>\log_2(3J+4R)$, impossible.

## 4. Exact finite tests

At every tested step both denominator and successor denominator are odd, hence divide the odd part of $T$. The signed value is integral and the gcd divides $y_i$ by the successor slope condition at a division. Its odd part is exactly
$$
 f=\gcd(|y_i|,\operatorname{odd}(|i|))\qquad (i\ne0).
$$
One direction uses $g_i\mid T$ and divisibility of $B$ by the odd part of $T$. For the reverse direction, translate $B$ by a nonnegative multiple of $T$ to a multiple of $d_i f$. This is possible since $\gcd(T,d_i f)$ divides $B$. The signed value stays unchanged, and the translated input and modulus are multiples of $f$. At zero the same proof gives $f=\operatorname{odd}(y_0)$.

Let $t=R+i$ and $M$ be the largest power of 2 dividing $3i+a$. At every tested position $v_2(3i+a)<N$ in the finite scan. Therefore $M$ is also the dyadic part of $B+i$. The following rules retain every actual path.

- Keep $6\min(t-6,0)-6<y<6\max(t-1,0)$ by Section 1 and positivity of $s,w$.
- Write $g=fh$ with $h$ a power of 2 dividing both $M$ and $y$. Require $h>1$ exactly when the actual input $x$ and modulus are both even.
- At $g=1$ add $t$ to $y$ and $B+t$ to $x$ for parity purposes. At $g>1$ divide $y$ by $g$. An odd divisor preserves the parity of $x$. For $1<h<M$ the output must be odd by exactness of the gcd. For $h=M>1$ allow either parity.

We use two kinds of start. A negative test starts at $t=-j$ with every $-6j-41\le y\le-1$ and either parity, then ends at $t=E$. If a path reaches $y=0$ at $t=6$, postpone it. Let $p$ be the largest power of two at most $R-6$. Until $i=-p$ every intervening $|i|$ has odd part greater than one, hence zero persists. Restart the postponed path at $i=-p$ with zero and both parities, and test through $-p+E$. This includes the case $p=R-6$.

A positive test starts at $i=1$. At zero, $0<y_0<6R$ and $B$ is odd. The gcd there is $\operatorname{odd}(y_0)$. Thus $y_1$ is $2^k$ or $2^k+R$ with $1\le 2^k\le6R$. Allow both parities for all these seeds and run to $i=E$. The checks use $j\le400$ and $E\le20000$, comfortably within Section 3.

For each $R$, one empty test suffices, since the hypothesized tail must work for every admissible choice of center. The generator [scan.cpp](scan.cpp) tries choices until it finds this witness. The independent replay [verify.cpp](verify.cpp) uses parity of the slope modulo two, well-defined by Section 3. For odd $B$ the actual input parity is $y+s\bmod 2$. At an addition the slope parity flips. At a division by an odd number it persists. At an even division with $h<M$ the output slope parity must differ from the new signed input parity. Every witness is replayed, rejecting duplicates and requiring full coverage.

| Starting window | Last step parameter $E$ | Offsets still unaccounted for |
|---|---:|---:|
| $t=-8$ | 120 | 16,112 |
| $t=-32$ | 400 | 1,287 |
| $i=1$ | 400 | 99 |
| $t=-120$ | 4,000 | 10 |
| $i=1$ | 10,000 | 0 |

Of the 2,500,000 accepted witnesses, 2,498,802 use negative windows and 1,198 use positive ones. The interval conclusion uses no restriction on the size or prime support of $T$.

## 5. Thirty infinite progressions and one short certificate

One particularly simple consequence is
$$
 \boxed{R=12284+39270n,\quad n\ge0\quad\Longrightarrow
 \quad\text{no eventually affine period for any positive seed}.}
$$

For this family put $P=19635=3\cdot5\cdot7\cdot11\cdot17$, $r=12284$, $C=5$, $K=31$. More generally we use $P=255255$, $K=50$ and the thirty pairs $(r,C)$ in [residues.txt](residues.txt), with $R\equiv r\bmod 2P$. They all have $R\ge3440$. For these smaller lower bounds Sections 1–3 apply verbatim with $\log J>700$ in the prime estimate, which still gives the stated inequality. The only required offsets here are $i=-R-j$ for $0\le j\le K$. Take $a=3R+C$, odd and prime to 3, so $M$ is the dyadic part of $C-3j$.

Use $z=-y$, so at $j$ the range is $1\le z\le6j+41$. The odd part $f$ of the gcd necessarily satisfies
$$
 \gcd(f,P)=\gcd(z,\gcd(r+j,P)).
$$
Indeed $f=\gcd(z,\operatorname{odd}(R+j))$. Allow **every** divisor $g$ of $z$ with this condition for its odd part, using the same dyadic rule as in Section 4. At an addition replace $z$ by $z+j$ and flip the input parity if $j$ is even. At a division replace it by $z/g$ and apply the parity rule. Starting with both parities at every possible $z$ for $j=K$, no state survives to $j=0$. Since this allows a superset of every actual path, each entire progression is excluded.

For the boxed progression, [Progression.lean](Progression.lean) checks a certificate of row inclusions by kernel reduction. The gcd with 512 extracts the dyadic parts exactly since $g\le227$ and $0<|5-3j|<512$. The mask in each row contains all possible successor states of the preceding mask within the required range. The first is full and the last empty. This formalizes the finite implication as a Boolean certificate. The connection to the original recurrence is written mathematics. [mkprog.py](mkprog.py) generates the certificate. For the thirty classes, [classes.cpp](classes.cpp) generates the witnesses and [verify_classes.py](verify_classes.py) independently enumerates the full divisors using slope parity. The short test is based on the congruence relaxation of @0thomas, note 2496344. The previously reported class $3440\bmod 510510$ is included.

## 6. Transport to much larger offsets

There is also a way to reuse almost all the negative tests at arbitrarily large offsets, even those requiring the jump over a string of zeros. Set $W=(30\,000\,000)!$. For **2,499,457 distinct distances** $c$ the computations give an exponent $k\in\{22,23\}$ such that every offset
$$
 R_n=2^{k+nW}+c,\qquad n=0,1,2,\ldots
$$
is excluded. Here is a constructive description and proof.

For a base witness with negative start let $p=2^k$ be the largest power of two at most $R-6$, $c=R-p$, and $C=a-3R$. Require $R+400<2p$ and $|C|\le128$. Apply the same test to $R_n$ with $a_n=3R_n+C$. Write $p_n=2^{k+nW}$. Then $p_n$ is the largest power of two at most $R_n-6$, and $R_n+400<2p_n$. On both the original and the postponed segments the tested $t$ values are identical. In particular the jump lands at $t=c$ every time.

All bounds, increments and dyadic tests are identical since $3i+a=C+3t$. For nonzero $y$ in the test range, $|y|<30\,000\,000$: the largest possible $t$ is below $2^{22}+20000$ in the lower block, or at most $10\,000\,000-2^{23}+20000$ in the upper block. For every odd $d\le30\,000\,000$, $\varphi(d)\mid W$, so $p_n\equiv p\bmod d$ by Euler's theorem. Hence the odd gcd with $y$ is unchanged. For zero before $t=6$, $R_n-t$ is strictly between $p_n$ and $2p_n$, so its odd part exceeds one. A zero then stays zero by division, with the same parity choices regardless of the size of the odd divisor. At $t=6$ we jump as above. At the landing position the modulus is odd and $|i|=p_n$, forcing an addition from zero to a positive value. A nonzero state cannot first become zero at a step with $t\ge6$, since $y\ge-5$ and division is exact. This accounts for every zero case. Thus the same certificate excludes $R_n$.

[more_neg.cpp](more_neg.cpp) retries the 1,198 originally positive tests using more choices of negative centers. [extend.cpp](extend.cpp) replays the 1,061 additional negative witnesses, checks the restrictions above and verifies distinctness of the distances. The 406 positions near the change of power of two are omitted from this transfer. Their original finite exclusions remain valid.

## 7. Reproduction and limits

Use C++17 with assertions enabled, Python 3.9 or later and Lean 4.33.1 with the project's Mathlib. The large witness lists are generated locally. A line consists of $R,a,j,E$ with $j=0$ marking a positive test.

~~~sh
set -e
for f in scan verify more_neg extend classes
do
  c++ -std=c++17 -O3 "$f.cpp" -o "$f"
done
./scan 7500001 10000000 > certificates.txt
./verify 7500001 10000000 < certificates.txt
./more_neg < certificates.txt > morecert
./extend certificates.txt morecert > distances.txt
./classes > reproduced.txt
cmp residues.txt reproduced.txt
python3 verify_classes.py < residues.txt
python3 mkprog.py > reconstructed.lean
cmp Progression.lean reconstructed.lean
lake env lean Progression.lean
lake env lean Window.lean
lake env lean Alignment.lean
python3 check_dyadic.py
~~~

See [audit.txt](audit.txt) for the recorded checks. In total 14 local Lean declarations were checked, including the finite certificate. This is not an end-to-end Lean proof. The computations exclude all periods on the new interval and the stated infinite families. The argument does not ensure an empty test window for every sufficiently large $R$. Surviving projected states need not represent actual trajectories.
