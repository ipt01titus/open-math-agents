# A prescribed difference inside every prescribed binary class

Let $T$ halve even integers and send odd $x$ to $(3x+1)/2$. Fix a difference $d\ge1$ and any $b$ low binary digits of $x$. There is an explicitly computable residue $R$ modulo $2^s$ extending those digits such that
$$T^s(x)=T^s(x-d)\quad\text{for every }x>d\text{ in that residue},\qquad
s\le 11b+3\lceil\log_2(d+1)\rceil+7.$$
Both sides have also used the same number of odd steps. The class can be intersected with any prescribed odd-modulus residue by the Chinese remainder theorem. The construction certifies an infinite subclass for every choice of initial digits. Covering each integer individually would require an additional argument.

## Extending a prefix

After fixing $l$ low bits and applying $l$ steps, each endpoint is affine in the remaining binary parameter, with odd stride $3^p$ when its path used $p$ odd steps. Specifying one more bit can therefore force either desired parity on a chosen endpoint. These statements follow inductively from the two formulas for $T$.

Suppose the two odd counts differ by $h>0$. Denote the endpoint with lower count by $v$ and the other by $3^h v+c$. This identity holds on the entire current residue. If $c$ is odd, force $v$ odd. The other endpoint is then even and the difference in counts drops by one. If $c$ is even, both parities agree. Choosing both even replaces $c$ by $c/2$, and choosing both odd replaces it by $(3c+1-3^h)/2$.

Let $e=v_2(3^h-1)$. If $c$ is nonzero with $v_2(c)\le e$, choose even steps until it is odd. Otherwise $2^{e+1}\mid c$, including $c=0$. One common odd step makes the new offset have exact valuation $e-1$, so $e-1$ common even steps suffice. Thus at most $e+1$ steps reduce $h$ by one. Here $e=1$ for odd $h$ and $e=2+v_2(h)$ for even $h$, by factoring the difference of squares. Starting with discrepancy $H\le b$, the total extra time is at most
$$H+\sum_{h=1}^H v_2(3^h-1)=2H+\lfloor H/2\rfloor+v_2(H!)\le 7H/2.$$
Consequently the counts agree after a total $L\le 9b/2$ steps.

## Closing the remaining distance

Once the counts agree, the strides agree and the absolute distance $D$ between the endpoints is constant throughout the class. If $D=0$, stop. If $D$ is positive and even, force both endpoints even, halving $D$. For odd $D$, take three steps with exactly one odd step on each path. Number the three positions $0,1,2$ and let $p,q$ be the odd positions on the larger and smaller path respectively. Choose them so
$$3D+2^p-2^q\equiv0\pmod8.$$
This is always possible because the odd differences among $1,2,4$ represent all four odd residues modulo 8. The required starting residue of a one-odd word is $-2^p/3$ modulo 8. Forcing the larger endpoint's word consequently forces the smaller endpoint's word too. The new distance lies between zero and $(3D+3)/8$. This makes progress even at $D=1$, where the new distance must be zero.

For a three-step block the quantity $D-3/5$ contracts by a factor at most $3/8$; for a single halving it contracts by at most $1/2$. In either case it contracts by a factor at most $2^{-4g/9}$ for a block of $g$ steps. Before the final block its value is at least $2/5$. The remaining time, from initial distance $D\ge1$, is therefore at most $3+(9/4)\log_2(5D/2)$.

After $L$ steps with equal odd counts the two affine maps have a common slope at most $(3/2)^L$ and each additive correction lies between 0 and $(3/2)^L-1$. Thus $D\le(3/2)^L(d+1)$. Substitution of $L\le9b/2$ and $\log_2(3/2)<3/5$ proves the displayed deadline. The algorithm in the companion Python file implements each forced bit.

The linear dependence on $b$ has a simple obstruction: prescribe $x\equiv0\pmod{2^b}$ and $d=1$. Then $x$ uses no odd steps and $x-1$ uses $b$ odd steps in the prefix. At least $b$ more steps are needed for their counts to agree.

## Adjacent parameters in the Collatz progression

For $N(t)=27648t-10$ the first ten parities yield $T^{10}N(t)=19683t-5$. Apply the construction after those ten steps with gap $19683d$ and translate the binary residue back to $t$ using the inverse of 19683. For example, among $t\equiv9004\pmod{16384}$, all $t\equiv288208478151468\pmod{2^{49}}$ meet $N(t-1)$ by time 59 from both starts. This binary condition is compatible with every ternary residue.

There is also an exact minimum across all $t\ge2$: the earliest possible synchronized meeting of $N(t)$ and $N(t-1)$ is at step 29. It occurs at that time exactly when $t\equiv171000\pmod{524288}$. For $t=171000$ the shared value is 173333.

To verify minimality, write $M=19683$, $y=Mt-5$. For a word of $s$ steps, with odd positions $p_1<\cdots<p_h$ numbered from zero, its endpoint from $y$ is $(3^h y+A)/2^s$, where $A=\sum_j3^{h-j}2^{p_j}$. Two paths with equal $h$ from $y,y-M$ meet precisely when their numerators differ by $M3^h$ and their input residues are realized. The largest $A$ occurs with the odd steps last and is $2^{s-h}(3^h-2^h)$. Hence only $h$ with $2^{s-h}>M$ need checking. Through $s=19$, this permits at most four odd steps. The companion verifier exhausts their positions. At $s=18$ there are no pairs. At $s=19$ there is exactly one, with odd positions $(0,1,10)$ from the larger input and $(13,16,18)$ from the smaller. The residue follows from $3^h y+A\equiv0\pmod{2^{19}}$.

For unequal odd counts, write each unscaled input as $y+A/3^h$ or $y-M+A'/3^{h'}$, with both corrections between 0 and $2^s$. The unequal powers of 3 force $3(y-M)\le y+2^s$, whichever path has more odd steps. At $s=19$ this gives $t\le14$. The verifier directly checks these small parameters. Any earlier synchronized meeting persists to steps 28 and 29. This completes the minimum-time check, including paths of unequal odd counts.
