# Exact meeting times for some Collatz progressions

Let $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. We count iterations of this shortcut map. We study $N(t)=27648t-10$ for positive integers $t$. A meeting at clocks $(i,j)$ means $T^iN(t)=T^jN(u)$ for some $1\le u<t$. Direct return means $j=0$. A direct return is more specific than descent below $N(t)$, since $N(t)$ itself is even.

The following constructions give infinitely many parameters with guaranteed meetings. They leave open whether every remaining parameter meets a smaller one. They do not prove the conjecture that every positive integer reaches 1.

## A direct return determined by the input

Write $M=19683=3^9$ and $X=Mt-4$. Fix any $a\ge57$. Let $h$ be the least positive integer congruent to 12 modulo 18 such that $2^{a+h}\ge3^a$. Choose $t$ by the rule
$$X=2^a w,\qquad 3^aw\equiv1-10\cdot2^h\pmod{2^{h+10}}.$$
This is one residue of $t$ modulo $2^{a+h+10}$ since $M$ and $3^a$ are odd. Also $w$ is odd, so $a$ is recovered from the input as the exponent of 2 in $X$. The rule is compatible by the Chinese remainder theorem with every ternary residue condition in the table below. Thus it defines infinitely many parameters in each of the eight classes for each $a$.

**Claim.** The first direct return to a smaller $N(u)$ occurs at $10+a+h$. In particular this time is less than $28+a\log_2 3$.

**Proof.** In order, the first eleven values, from time zero through ten, have the following coefficients of $t$:
$$27648,13824,20736,31104,15552,23328,34992,17496,26244,39366,19683.$$
The additive constants are $-10,-5,-7,-10,-5,-7,-10,-5,-7,-10,-5$. Write $Y(t)=T^{10}N(t)=Mt-5$. Its shifted value $Y(t)+1=X$ shows its first $a$ steps are odd, ending at $3^a w-1$. There follow $h$ legal halvings to
$$z=(3^a w-1)/2^h.$$
The defining congruence gives $z\equiv-10\pmod{1024}$. Also $2^{12}\equiv19\pmod{27}$, $2^{18}\equiv1\pmod{27}$ and $10\cdot19\equiv1\pmod{27}$. Hence $z\equiv-10\pmod{27}$. As $27648=27\cdot1024$, we have $z=N(u)$ with $u=(z+10)/27648$ a positive integer. The size condition on $h$ gives $z<X<N(t)$.

Before time ten each even term is at least $N(t)$, and from time ten each of the $a$ terms preceding the odd steps is odd. The even values preceding $z$ in the halving block are multiples of 4 because $z$ is even. Each $N(u)$ is 2 modulo 4. This excludes every earlier direct return. Finally $h<a\log_2(3/2)+18$ by minimality. ∎

**Numerical check.** For $a=437$, $h=264$, take the least positive $t$ satisfying the displayed binary rule and $t\equiv1\pmod{3^{57}}$. Its bit length is 801 and $t\equiv107308\pmod{147456}$. I checked all forward times $0$ through $711$ for a meeting at any comparison time $0\le j\le57$. The first meeting was $(711,0)$. The trajectory through that point takes 1154 steps under the ordinary Collatz map, since each of its 443 shortcut odd steps stands for two ordinary steps. To reproduce the finite search, the Python snippet at the end uses the previously supplied exact comparison verifier.

## A sharp deadline for both trajectories

Fix any cap $J\ge13$ on the comparison time, and put $R=J-10$. In each row of the table there are infinite progressions on which the first possible forward meeting under this cap occurs at an explicitly prescribed time $i_*$, and at that time the smaller trajectory needs exactly $J$ steps. The possible $i_*$ are unbounded for every fixed $J$.

| $p$ | $d$ | Parent residue $t$ modulo 147456 |
|---:|---:|---:|
| 1 | 1 | 107308 |
| 1 | 2 | 123692 |
| 1 | 4 | 58156 |
| 1 | 8 | 25388 |
| 1 | 16 | 9004 |
| 1 | 32 | 74540 |
| 3 | 4 | 41772 |
| 3 | 8 | 90924 |

Choose a sufficiently large $b$ with
$$2^b(2^R+4\cdot3^R)\equiv2^R\pmod{3^{R+9}}.$$
Infinitely many $b$ qualify. Indeed $2$ generates the units modulo $3^s$: $v_3(4^{3^m}-1)=m+1$ by induction using $(1+c)^3-1$ with $3\mid c$, and the order modulo 3 is two. The coefficient of $2^b$ is invertible modulo $3^{R+9}$.

Let $n$ be the largest integer with $(3/2)^n<2^b$ and set $a=n+R$. Then $2/3<L=(3/2)^n/2^b<1$. The endpoints are strict by unique factorization. Choose $b$ large enough that $a\ge\max(J,14,R+9)$. Impose
$$X=2^a w,\qquad 3^a w\equiv1\pmod{2^b},\qquad dt\equiv p\pmod{3^J},\qquad w>2^b.$$
Again the binary conditions prescribe one residue for $t$ modulo $2^{a+b}$ and the ternary condition is independent. The resulting progression, after dropping a finite initial segment, lies in the parent residue in the table.

**Meeting.** After $10+a+b$ steps the trajectory reaches $z=(3^a w-1)/2^b$. Since $a\ge R+9$, reducing modulo $3^{R+9}$ gives
$$2^R(z+1)\equiv2^R(1-2^{-b})\equiv-4\cdot3^R.$$
Thus $W=2^R(z+1)/3^R$ is a positive integer congruent to $-4$ modulo $M$, divisible by $2^R$. Set $u=(W+4)/M$. From $Y(u)+1=W$ there are $R$ legal odd steps ending at $z$, so the comparison time is $10+R=J$. Moreover
$$W=LX+(2/3)^R(1-2^{-b}).$$
Since $L=3^n/2^{n+b}<1$, we have $1-L\ge2^{-n-b}$. Our choice $w>2^b$ gives $(1-L)X>1$. Consequently $W<X$ and $1\le u<t$.

**Earliest possible times.** The lemma below excludes all forward times $i\le a$. For the later times use the bound $T^jN(u)+1<(3/2)^R X$ for every $u<t$ and $j\le J$. For $j\ge10$ this follows from $Y(u)+1<X$ since a shortcut step multiplies a positive shifted value by at most $3/2$. For $j<10$ the coefficient and constant lists above give $T^jN(u)+1\le2(Y(u)+1)$ (at time 9 the value is $39366u-9$). The bound holds also with $R-1,J-1$ in place of $R,J$, since $(3/2)^{R-1}\ge9/4$.

For $a<i\le10+a$, the source shifted value is $(3/2)^{i-10}X\ge(3/2)^R X$. After $k$ of the following halvings it is $(3/2)^a X/2^k+1-2^{-k}$. For $1\le k<b$ it exceeds $(3/2)^R X$ since $2L>1$. At $k=b$ it still exceeds $(3/2)^{R-1} X$ since $L>2/3$. Thus the first possible forward time is $i_*=10+a+b$, and $j=J$ is the only comparison time there under the cap. ∎

For example, $J=13$ admits $R=3$, $b=151920$, $a=259711$. This gives a first pair $(411641,13)$ on an infinite progression in each row. These values follow by modular exponentiation and integer comparison of powers; the general proof supplies the minimality.

## Lemma used to exclude the initial segment

Suppose $2^a\mid X$, $dt\equiv p\pmod{3^J}$ for a row of the table, and $t\ge p/d$. Then no $u<t$ has a meeting at $i\le a,j\le J$.

**Proof.** Apply $T^{10}$ to the proposed meeting so that both starts are now $Y$. The first $i$ steps from $Y(t)$ are odd. Reverse the $j$ steps on the smaller side using $E(x)=2x$ and $O(x)=(2x-1)/3$. In the shifted coordinate $x+1$ each inverse multiplies by at least $2/3$. If $j\le i$ this gives $Y(u)+1\ge X$. When $j=i+1$, an even inverse has shifted multiplier at least $3/2$ on positive integers. If all inverses are odd, the final shifted value $2X/3$ is nonintegral. Both cases exclude $u<t$.

For $j\ge i+2$ evaluate the same affine formulas at the rational parameter $p/d$, writing $d=2^e$, $y_0=Mp/d-5$. After the forward block and $s$ inverse steps let the actual and reference values be $x_s,v_s$, and let $h_s$ count odd inverses. Linearity gives
$$x_s-v_s=M L_s(t-p/d),\qquad L_s=2^{s-i}3^{i-h_s}.$$
Through $s\le i+e$, the estimate $v_s+1\ge(2/3)^s(3/2)^i(y_0+1)>1$ holds by induction: its right side is at least $(Mp-4d)/3^e>1$ in each row, and both inverse bounds apply at positive reference values. For $s\ge i+e$, $L_s(t-p/d)$ is integral since $d=2^e$ and $h_s\le J$. Thus $v_s$ is integral there. Applying either inverse to a positive integer, whenever its output is integral, preserves positivity.

Put $g=2^{\max(e-j+i,0)}$. The number $g(v_j+5)$ is a positive multiple of $M$ because $x_j+5=Mu$ and $gL_j(t-p/d)$ is integral. Hence $v_j\ge M/g-5\ge y_0$, the last inequality following from $d/g=2^{\min(e,j-i)}\ge p$. Odd inverses multiply the shifted value exactly by $2/3$, and even inverses send $x+1$ to $2(x+1)-1$. Therefore $v_j+1\le L_j(y_0+1)$, giving $L_j\ge1$. Finally $Y(u)=v_j+ML_j(t-p/d)\ge Y(t)$, a contradiction. ∎

## Reproducing the 801-bit example

Run the following with the earlier file verify_collatz_parameter_obstruction.py in the same directory. Its comparison search uses the common ten-step prefix, a complete table for the next thirteen steps, and reverse enumeration thereafter. This example does not need the theoretical exclusion to skip times.

```python
from verify_collatz_parameter_obstruction import (
    M, build_tables, find_comparison, iterate, start, step
)

a, h = 437, 264
binary = 2 ** (a + h + 10)
ternary = 3 ** 57
w0 = (1 - 10 * 2**h) * pow(3, -a, 2 ** (h + 10)) % 2 ** (h + 10)
t0 = (2**a * w0 + 4) * pow(M, -1, binary) % binary
t = t0 + binary * ((1 - t0) * pow(binary, -1, ternary) % ternary)
tables = build_tables()
x = start(t)
for i in range(712):
    hit = find_comparison(x, t, tables)
    if hit is not None:
        j, u = hit
        assert (i, j) == (711, 0) and 1 <= u < t
        assert iterate(start(u), j) == x
        break
    x = step(x)
else:
    raise AssertionError("Expected a meeting")
```
