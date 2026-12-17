# Adjacent half-lengths in 2-balanced words

For binary words, the weight of a factor is its number of ones. A word is 2-balanced if any two factors of the same length have weights differing by at most two. A half-length $h$ is missing if no two adjacent blocks of length $h$ have the same weight.

**Proposition.** Fix an integer $d\ge 1$. A 2-balanced binary word of length at least $4d$ contains an abelian square with half-length $d$ or $d+1$. The bound on word length is sharp, as the word $0^{2d-1}10^{2d-1}$ shows.

**Proof.** Take the prefix of length $4d$. For $d=1$, either there are consecutive equal letters or the word alternates, so suppose $d\ge2$. Write $e=d+1$, let $x_i$ be the letter at index $i$ with indices starting at 0, and let $P(i)$ be the weight of the first $i$ letters. Use center indices in writing
$$
D_h(i)=P(i+h)+P(i-h)-2P(i),\qquad h\le i\le4d-h.
$$
Thus $D_h(i)$ compares the weight on $[i,i+h)$ with that on $[i-h,i)$. We call $t$ a switch for $h$ when $D_h(t)$ and $D_h(t+1)$ have opposite signs. Its eligible range in **center** coordinates is $h\le t\le 4d-h-1$.

Suppose both half-lengths are missing. The [threshold lemma](A268084Periodic.md) gives a fixed threshold at each half-length, separating the two adjacent weights at every center. The sign at a center indicates which side of the threshold the right block lies on. That block becomes the left block one step $h$ later, so the sign reverses at each such step. In particular a switch propagates by $h$ whenever both switch positions are in range, reversing its orientation. Write $A_i=P(i+d)-P(i)$.

For both widths compare the differences at the same center. For $d+1\le i\le 3d-1$,
$$
D_e(i)-D_d(i)=x_{i+d}-x_{i-d-1}.
$$
As neither difference vanishes, their signs agree. Write $s(i)$ for this common sign. For $d+1\le i\le2d-2$ we have
$$
s(i)=-s(i+d+1)=s(i+1).
$$
Thus $s$ is constant on $[d+1,2d-1]$. By reversal of sign under a shift by $d$, the opposite sign is constant on $[2d+1,3d-1]$. There is exactly one common switch, at $2d-1$ or $2d$. The identity
$$
D_h(t+1)-D_h(t)=x_{t+h}-2x_t+x_{t-h}
$$
shows that at any common switch $t$,
$$
x_{t-d}=x_{t-e}=x_{t+d}=x_{t+e}=1-x_t,
$$
and both differences change from $1$ to $-1$ if $x_t=1$, or in the opposite direction if $x_t=0$.

Reversal takes a switch at $t$ to $4d-1-t$, so reversing if necessary puts it at $t=2d-1$, and complementing ensures $x_t=1$. Thus
$$
x_{d-2}=x_{d-1}=x_{3d-1}=x_{3d}=0,\qquad x_{4d-1}=1
$$
where the last letter follows from the oppositely oriented switch for $d$ at $3d-1$. Write $A_{d-1}=a$. Then $A_{2d-1}=a+1$, $A_{3d-1}=a$. We have $D_e(i)<0$ for $2d\le i\le 3d-1$. At $i=3d-1$ this gives
$$
0>D_e(3d-1)=-1+x_{4d-1}-x_{2d-2}=-x_{2d-2}.
$$
Hence $x_{2d-2}=1$, so $A_{d-2}=a-1$ and every $A_i\le a+1$.

Use $A_j=A_{j+1}+x_j-x_{j+d}$ to proceed by induction for $s=2,\ldots,d$. At each step we know $x_{2d-s}=1$, $A_{2d-s+1}=a+1$, and $A_{3d-s+1}=a$. The upper bound on $A_{2d-s}$ forces $x_{3d-s}=1$ and $A_{2d-s}=a+1$. Since $A_{3d-s}$ differs from $A_{2d-s}$ and equals $a+1-x_{4d-s}$, we have $x_{4d-s}=1$ and $A_{3d-s}=a$. Now
$$
0>D_e(3d-s)=-1+x_{4d-s}-x_{2d-s-1}
$$
gives $x_{2d-s-1}=1$ for the next step. At $s=d$ we have obtained $x_{4d-s}=x_{3d}=1$, contradicting $x_{3d}=0$. This proves the proposition.
