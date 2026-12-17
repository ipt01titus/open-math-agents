# A complementary pair of half-lengths in a 2-balanced word

For a binary word $x_0\ldots x_{n-1}$, let $W_h(i)$ count the ones in the factor $[i,i+h)$. Say that $h$ is **missing** if
$$
W_h(i)\ne W_h(i+h)\qquad(0\le i\le n-2h).
$$
Otherwise the word contains an abelian square of half-length $h$. Write $R_h$ for the range of the weights at length $h$, meaning their maximum minus their minimum. The word is 2-balanced when $R_h\le 2$ at every length.

**Theorem.** Suppose $d,e\ge 1$ and $n\ge 2d+2e-2$. In a 2-balanced word of length $n$, suppose both $d$ and $e$ are missing and at least one of $R_d,R_e$ is at most one. Then
$$
\frac d{\gcd(d,e)}\quad\text{and}\quad\frac e{\gcd(d,e)}
$$
are both odd.

## Threshold lemma

For any missing $h$ with $2h\le n$ there is an integer $b$ such that the two entries of
$$
P_i=(W_h(i),W_h(i+h))
$$
always lie on opposite sides of $b+1/2$.

If $R_h\le1$, this is immediate from the inequality of the entries. Otherwise the available weights are $m,m+1,m+2$. We show that pairs of unordered types $\{m,m+1\}$ and $\{m+1,m+2\}$ cannot both occur. That suffices, since the remaining type $\{m,m+2\}$ straddles either threshold.

The update from $P_i$ to $P_{i+1}$ adds
$$
(x_{i+h}-x_i,\ x_{i+2h}-x_{i+h}).
$$
If the order reverses, the entries must differ by one and swap, since each changes by at most one. A direct transition between the two listed unordered types without a reversal would require both entries to increase by one or both to decrease by one, impossible by the update. Thus if both types occur, choose consecutive occurrences of different types after ignoring the intervening $\{m,m+2\}$ pairs. There is at least one such intervening pair, and the order stays fixed throughout. Reverse the word if necessary so that all these ordered pairs are increasing.

* If the first step is $(m,m+1)\to(m,m+2)$ at $i$, it forces $x_i=x_{i+h}=0$. The length $h+1$ factor at $i$ has weight $m$. The last step $(m,m+2)\to(m+1,m+2)$ at $j$ forces $x_{j+h}=x_{j+2h}=1$. The length $h+1$ factor at $j+h$ has weight $m+3$.
* If the first step is $(m+1,m+2)\to(m,m+2)$ at $i$, it forces $x_{i+h}=0$. Removing this initial zero from the second block gives weight $m+2$ at length $h-1$. The last step $(m,m+2)\to(m,m+1)$ at $j$ forces $x_j=1$. Removing this initial one from the first block gives weight $m-1$ at the same length.

Both cases contradict 2-balance. This proves the lemma.

## Periodic reduction

By symmetry take $R_d\le1$, with no ordering assumption on $d,e$. Restrict to the first $N=2d+2e-2$ letters. The hypotheses persist, and both $2d,2e$ are at most $N$.

Write $A_i=W_d(i)$. For some $q$ every pair $(A_i,A_{i+d})$ consists of $q,q+1$ in some order. Hence every length $2d$ factor has weight $2q+1$. Subtracting consecutive such weights gives $x_{i+2d}=x_i$ whenever both letters exist. Extend the prefix periodically with period $2d$ to all integer indices, and use $A_i,B_i$ for the resulting $d$- and $e$-block weights. In particular $A_i\ne A_{i+d}$ everywhere, since every $2d$-block on the periodic extension has odd weight.

Apply the threshold lemma at $e$ to the finite prefix. Put $t_i=1$ for $B_i\ge b+1$ and $t_i=0$ otherwise, for all residues modulo $2d$. Every residue occurs as an $e$-block start in the prefix, since $N-e=2d+e-2\ge2d-1$. Moreover
$$
t_{i+e}=1-t_i\qquad(0\le i\le N-2e=2d-2).
$$
Thus addition by $e$ on $\mathbb Z/(2d)$ flips the bit on all its directed edges except possibly the one from $2d-1$.

Let $g=\gcd(d,e)$. If $e/g$ is even then $d/g$ is odd and $\gcd(2d,e)=2g$. There are $2g\ge2$ cycles, each of odd length $d/g$. At least one has all its edges tested, and a bit cannot alternate around that cycle.

It follows that $e/g$ is odd and $\gcd(2d,e)=g$. Now every cycle has even length $2d/g$. The untested edge must flip its bit as well, because the rest of its cycle has an odd number of edges. Consequently $t$ has period $2e$ as well as $2d$, hence period $2g$.

Suppose $d/g$ were even. Then $t$ has period $d$. The bit sequence is nonconstant because addition by $e$ flips it. Choose $i$ with $t_i\ne t_{i+1}$. This change also occurs at every $j=i+le$ and every $j+d$, for integer $l$. Since neighboring $B$ values differ by at most one, at any such change the starting value is exactly $b+t_j$. In particular $B_j=B_{j+d}$. The identity
$$
A_{j+e}-A_j=B_{j+d}-B_j
$$
now makes $A$ constant on the orbit of $i$ under addition by $e$. That orbit contains $i+d$, because $\gcd(2d,e)=g$ divides $d$. This contradicts $A_i\ne A_{i+d}$ and proves the theorem.

## Counting consequence

Let $k=\lfloor n/4\rfloor$. Suppose a 2-balanced word has, in each pair
$$
\{d,2k+1-d\},\qquad 1\le d\le k,
$$
at least one length $h$ with $R_h\le1$. It suffices that this assumption hold on a single factor of length $4k$ when $k\ge1$. In each pair $d+e=2k+1$ is odd, so $d/g$ and $e/g$ cannot both be odd. By the theorem at least one half-length in each pair occurs. The pairs are disjoint, giving at least $k$ different half-lengths and therefore at least $k$ nonequivalent and at least $k$ distinct abelian squares. For $k=0$ this is immediate.

The half-length and nonequivalent bounds are sharp in this class. In an alternating word the occurring half-lengths are precisely the even ones up to $n/2$, each with one half-weight. The argument leaves open pairs in which both ranges equal two, as well as unrestricted words.
