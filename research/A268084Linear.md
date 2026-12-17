# A linear lower bound for inequivalent abelian squares in binary words

**Theorem.** Every binary word of length $n\ge4$ has at least $2^{-48}n$ anagram classes of nonempty abelian-square factors. It has at least as many distinct abelian-square words. In particular, both minima in the conjecture have order $\Theta(n)$.

An abelian square has two consecutive nonempty halves with the same letter counts. Its type is the pair of counts in a half. Write $T$ for the number of types realized in the given word. This note concerns the conjecture in the [OEIS A268084 comments](https://oeis.org/A268084). This is a written proof. The accompanying Lean files establish separate bounds and special cases. The constant is deliberately conservative. The conjectured $\lfloor n/4\rfloor$ lower bound remains open here.

For the upper bound take the word $a^{\lfloor (n-1)/2\rfloor} b a^{\lfloor n/2\rfloor}$. Any abelian square contains an even number of copies of each letter, so only the powers $a^{2j}$ occur as squares. Both counts are $\lfloor n/4\rfloor$.

**Proof outline.** Record the two letter counts of each prefix. If a positive width $d$ is absent, a second difference of this path has a restricted sign pattern. When many widths are missing we can smooth the path to obtain strictly increasing slopes after a possible sign reversal. We subdivide until there are many realized widths. For well-separated final intervals, the corresponding ranges of smoothed slopes are disjoint. To count a type inside the designated slope range, we first control all sufficiently long secants by a one-sided estimate. We then repeatedly halve a width. At a present width the endpoints of a square give a controlled secant of twice the width. At a missing width the sign rule passes the secant control to the next step.

Intervals of indices have integer endpoints. Length means endpoint difference. All slopes used for counting are signed by the same fixed sign $\sigma$ throughout.

## 1. Projected widths and the sign of a second difference

Name a majority letter $a$, with $N\ge n/2$ copies, and write $b$ for the other letter. Plot the letter counts of every prefix, including the empty prefix, as integer points in the plane. For $0\le j\le N$, let $P(j)$ be the least count of $b$ in column $j$, that is, among prefixes having exactly $j$ copies of $a$. Set $P(N+1)=n-N$. Column $j$ consists of every integer height from $P(j)$ through $P(j+1)$. We have $0\le P(j)\le N$.

The width of a type is the number of copies of $a$ in one half. For a positive width $d$ write

$$
\Delta_d P(i)=P(i-d)+P(i+d)-2P(i).
$$

Consider columns $i-d,i,i+d$. Selecting a three-term arithmetic progression of heights from these columns gives an abelian square with $d$ copies of $a$ per half. Indeed, the three prefixes are in increasing order because their column indices strictly increase.

Call $d$ missing if there is no type $(d,y)$ for any $y$. For a missing $d$, the second difference is nonzero everywhere on $d\le i\le N-d$. Its sign can switch **at most once**. To prove this, a change from negative at $i$ to positive at $i+1$ would give

$$
P(i-d)+P(i+d)<2P(i)\le 2P(i+1)<P(i-d+1)+P(i+d+1).
$$

The two endpoint heights range independently in integer intervals, so their sums include $2P(i)$. Taking $P(i)$ in the central column gives the forbidden square. Thus only a positive-to-negative switch is possible. Exactly the same argument applies on any consecutive subinterval of columns when no such square occurs there.

On an index interval $[L,L+R]$ inside $[0,N]$, a width is **present** when the three column indices of a witnessing square lie in $[L,L+R-1]$. Omitting the final index ensures that the heights defining each column come from values of $P$ on this interval. A missing width has the sign property at every centre in $[L+d,L+R-1-d]$.

We also need the sign for arbitrary heights. Suppose $d$ is missing and both $i,i+1$ are admissible centres with $\sigma\Delta_dP>0$ there for a sign $\sigma\in\{-1,1\}$. Then

$$
\sigma (u+w-2v)>0
$$

for **every** choice of heights $u,v,w$ in columns $i-d,i,i+d$. Indeed, if the two endpoint heights together have at least one unit of variation, their sums fill an integer interval of length at least one. Subtracting twice the central height as it varies therefore produces all integers from the minimum to the maximum. Zero is excluded by absence. If both endpoint heights are fixed, the two extreme central choices have the required sign by the tests at $i$ and $i+1$.

## 2. Finding an interval with many strict inequalities

Fix $K=2^{18}$ and $A=32$. Take $n\ge2^{40}$. Let $R_0$ be the largest power of two at most $N/256$ and set $M_\star=R_0/K$, an integer. If more than $M_\star/50$ widths through $A M_\star$ are present in $[0,N]$, they already prove the theorem since $M_\star/50>n/(2^{10}\cdot 50K)$. Otherwise choose a missing $m_\star\in[M_\star,2M_\star]$. The sign rule gives a constant-sign interval of at least $N/3$ consecutive centres for this width. Let $I$ be its middle third, rounding inwards, and choose $F=\sigma P$ so that $\Delta_{m_\star}F>0$ on the whole constant-sign interval.

For an integer $s\ge1$ put

$$
K_s(j)=\frac{\max(0,s-|j|)}{s^2},\qquad
(K_s*F)(i)=\sum_j K_s(j)F(i-j).
$$

These weights sum to one, and we only use averages where all terms with positive weight are defined. For a positive integer $m$ write $G=K_m*F$. Expanding the second difference of the triangular weights gives

$$
\Delta_1 G=\Delta_m F/m^2,\qquad
\Delta_s G=s^2 K_s*\Delta_1 G. \tag{1}
$$

Apply (1) with $m=m_\star$. For every missing $d\le A M_\star$ we have $\Delta_d F\ge1$ throughout $I$. Otherwise the negative sign at a point persists in at least one direction up to the boundary of the admissible centres for $d$, by Section 1. Since $d,m_\star<N/10^4$, we can fit $[x-m_\star,x+m_\star]$ inside that negative part with $[x-d,x+d]$ in the original constant-sign interval. Then $K_{m_\star}*\Delta_dF$ is negative at $x$ while $\Delta_d G$ is positive by (1), a contradiction since they are equal.

## 3. An averaging lemma with missing widths

We want to compare the value at a point with triangular averages, even though some widths can fail the midpoint inequality. Here is the precise observation.

Let $m\ge1$. Call an integer width good if it belongs to a specified set containing all but at most $m/10$ of the integers from $1$ to $12m$. Consider a function $f$ on an integer interval and a value $v$ at $z$, which may differ from $f(z)$. Assume the midpoint inequality

$$
2f(i)\le f(i-d)+f(i+d)
$$

at all good widths within $[z-5m,z+5m]$ whenever all three points lie there. Assume it also holds with $v$ on the left in place of $f(z)$ at $i=z$. Write $H=K_m*f$. We claim

$$
4v\le H(z-4m)+H(z-2m)+H(z+2m)+H(z+4m). \tag{2}
$$

Make a left list with $m-|e-2m|$ copies of each integer $e$ satisfying $|e-2m|<m$, and a right list with $m-|e'-4m|$ copies of each $e'$ satisfying $|e'-4m|<m$. Both lists have length $m^2$. Pair entries of the same parity subject to the condition that both

$$
b=(e'-e)/2,\qquad r=(e'+e)/2 \tag{3}
$$

are good. These are positive integers at most $4m$.

A complete pairing exists. Within each parity the lists have the same size, as the right list is a translate by $2m$. For $m\ge10$ each parity has at least $(m^2-1)/2$ entries per side. Indeed the weights count ordered pairs from $0,\ldots,m-1$ by their difference, and the parity sizes count pairs with equal and opposite parities. For a fixed entry at most $2m/10$ distinct values on the other side are excluded by (3), hence at most $m^2/5$ entries. Every entry can therefore be paired with more than half the opposite list of its parity. If a maximum pairing left one entry unmatched on each side, all their possible partners would be matched. Some matched pair would connect their two sets of partners by the pigeonhole principle. Replacing it by two pairs increases the size, a contradiction. For $m<10$ there are no bad widths.

For each pair apply the inequality at $z$ of width $b$ and at $z\pm b$ of width $r$. This yields

$$
4v\le f(z-e)+f(z+e)+f(z-e')+f(z+e').
$$

Averaging these inequalities gives exactly (2).

## 4. Dyadic intervals with enlarged windows

Choose a root interval of length $R_0$ with integer centre $c_0$ such that $[c_0-8R_0,c_0+8R_0]$ lies in $I$. This is possible since $|I|\ge N/10$. We have

$$
R_0>N/2^9\ge n/2^{10},\qquad m_\star\le2^{-17}R_0.
$$

We bisect intervals exactly at their centres. For a cell $C$ of length $R$ and centre $c$, define the window $W_C=[c-8R,c+8R]$ and its interior region $V_C=[c-6R,c+6R]$. Child windows lie in the parent interior region. Use the presence convention from Section 1 on $W_C$, including columns up to one before its right endpoint.

The root is declared nonterminal, with $m_C=m_\star$, $M_C=M_\star$. At every nonterminal cell we have

$$
M_C\le m_C\le 2M_C,\qquad m_C\le2^{-17}R,
\qquad G_C=K_{m_C}*F,\qquad
\Delta_1 G_C\ge1/m_C^2\text{ on }V_C. \tag{4}
$$

Among $1\le d\le A M_C$, all but at most $M_C/10$ widths are missing in the test interval and have $\Delta_dF\ge1$ throughout $V_C$. For the root the test interval is $[0,N]$, and the assertion follows from Section 2. For other nonterminal cells it is $W_C$. Write $g_C(x)=G_C(x)-G_C(x-1)$, so $g_C$ is strictly increasing there.

For each child $C$ of a nonterminal cell $B$, apply the following rules.

* If $R<K$, make $C$ a short terminal. Its length is exactly $K/2$.
* Otherwise put $M_C=R/K$, an integer. If more than $M_C/50$ widths through $A M_C$ are present in $W_C$, make $C$ a long terminal.
* In all other cases make $C$ nonterminal. Choose any missing $m_C\in[M_C,2M_C]$ and bisect again.

We verify (4) and the stated exception bound inductively. For a nonterminal child and any missing $d\le A M_C$, the sign rule applies to $\Delta_d F$ on $[c-8R+d,c+8R-1-d]$, allowing at most one switch. If $\Delta_d F$ were negative somewhere in $V_C$, it would stay negative from that point to at least one end of this larger interval. The resulting negative interval has length at least $2R-1-d\ge R$. Since $m_B\le 2^{-16}R$, it contains $[x-m_B,x+m_B]$ for some $x$. But

$$
(K_{m_B}*\Delta_d F)(x)=\Delta_d G_B(x)
=d^2(K_d*\Delta_1G_B)(x)>0
$$

by (4), since $[x-d,x+d]\subset W_C\subset V_B$. This contradicts negativity on the support of the first average. Thus every missing width in this range satisfies $\Delta_d F\ge1$ throughout $V_C$. This proves the induction by (1).

## 5. Selecting terminal cells and types

The process stops after finitely many bisections, since a cell of length less than $K$ is terminal. All terminals together have total length $R_0$. For a short terminal first test for a type with $d=1$ using just the columns of the cell, again omitting the last column. Discard the cell if no such type occurs there. To bound the loss, let $[a,a+R]$ be a discarded cell. The $R-2$ consecutive second differences at centres $a+1,\ldots,a+R-2$ have at most one sign switch and are nonzero integers. With $k=\lfloor R/5\rfloor$, at least $2k-1$ consecutive ones have the same sign. Weight them by $1,2,\ldots,k-1,k,k-1,\ldots,2,1$. Their sum has absolute value at least $k^2$ and equals a second difference of $P$ at distance $k$. Its absolute value is at most $P(a+R)-P(a)$ by monotonicity. Thus

$$
P(a+R)-P(a)\ge R^2/36.
$$

The discarded cells have disjoint interiors and length $K/2$, so their total length is at most $72n/K<R_0/2$.

Among the remaining terminals, choose a cell of largest length $R$, retain it, and remove it and all cells whose centres are within $100R$ of its centre from further consideration. Repeat until none remain. At a step the cells removed, including the retained one, have total length at most $201R$ since their interiors are disjoint. The retained cells have total length at least $R_0/402$, and distinct retained cells with centres $a,b$ and lengths $R_a,R_b$ satisfy

$$
|a-b|>100\max(R_a,R_b). \tag{5}
$$

For each retained cell $C$ select at least $R/(100K)$ distinct present widths $R/(100K)\le d\le AR/K$ in its window. This follows from the test for long terminals after dropping widths below $M_C/100$, and from the short-terminal test otherwise.

For each retained terminal $C$ use its parent $B$ to define

$$
J_C=[g_B(c-10R),g_B(c+10R)].
$$

These indices lie in $V_B$ since the two centres differ by $R/2$.

## 6. Exact control of long secants

Fix a retained terminal $C$ and write $m=m_B$, $G=G_B$, $g=g_B$. Set $D=10m$. A signed secant between two columns $x<y$ with chosen heights $u,v$ has slope $\sigma(v-u)/(y-x)$. We prove that

$$
x,y\in[c-9R,c+9R],\quad y-x\ge2D
\quad\Longrightarrow\quad
\sigma(v-u)/(y-x)\in J_C. \tag{6}
$$

Start with $p=\min J_C$. Subtract $px$ from the signed heights. Write $f(x)=F(x)-px$ for the corrected reference value, $f_u(x)=\sigma u-px$ for any corrected height at $x$, and $H=G-px$ for the corrected smoothed function. The first differences of $H$ are nonnegative and increasing on $[c-10R,c+10R]$.

We prove two one-sided estimates. In all the calculations starting at $z\in[c-9R,c+9R]$, shifts of up to $3D$ are allowed, since $3D< R/8$ by $m\le 2^{-16}R$. All midpoints and their successors used for Section 1 are inside $V_B$. A good width here means one of the missing widths with the sign guaranteed at the parent in Section 4. In particular $m$ is good. The inequalities at these widths hold for arbitrary column heights by Section 1, and subtracting an affine function preserves them.

First, for every point $x$ within $2D+4m$ of $z$, (2) gives

$$
f_u(x)\le H(x+4m) \tag{7}
$$

for every height $u$ in that column, including the reference height. Indeed $H=K_m*f$ since smoothing preserves lines, and all four averages in (2) are at most $H(x+4m)$ by monotonicity. The lemma applies because $12m\le A M_B$ and there are at most $M_B/10\le m/10$ exceptions. The largest shift used in this part is $2D+9m<3D$.

For the other direction fix any integer $e\in[D-m,D+m]$. There is $b\in[1,m]$ such that $b,e-b,e+b$ are good. In fact all candidates are positive and at most $12m\le A M_B$, and at most $3M_B/10$ choices are excluded. Put $x=z-e$. Apply first the inequality of width $b$ at $x$, then those of widths $e-b$ at $x+b$ and $e+b$ at $x-b$, using the given height at $z$. We get

$$
2f(x)\le f(x-b)+f(x+b)
\le f_u(z)+\tfrac12(f(z-2e-2b)+f(z-2e+2b)).
$$

The last average is at most $H(z-D)$ by the reference-point bound and monotonicity, since $z-2e+2b+4m\le z-D$. Average the resulting inequality $f_u(z)\ge2f(z-e)-H(z-D)$ over $e$ with weights $K_m(e-D)$. The average of $f(z-e)$ is exactly $H(z-D)$, since smoothing preserves lines. Thus

$$
f_u(z)\ge H(z-D). \tag{8}
$$

For $y-x\ge2D$, (7) at $x$ and (8) at $y$ give $f_u(x)\le f_v(y)$. This proves the lower slope bound. For $p=\max J_C$ instead use the corrected values in reverse index order. At reversed index $-i$ the first difference becomes $p-g(i+1)$. These differences are nonnegative and increasing in the reversed order. We use them only within $9R+3D$ of $c$, so the shift by one stays inside the range defining $J_C$. The midpoint inequalities are invariant under reversal, and the reference points are still the original $P(i)$ read backwards. The argument gives $f_v(y)\le f_u(x)$ for this $p$. This proves (6).

## 7. Halving a width

For each width $d$ selected in Section 5, let $j\ge1$ be the least positive integer with $t=2^j d\ge2D$. Then $j\le13$, since $m=m_B\le4R/K$ and $d\ge R/(100K)$ give $2D/d\le8000<2^{13}$. Also $t\le\max(2d,4D)<R/6$ by $d\le AR/K$ and $m\le2^{-16}R$.

Initially take the index interval $[c-9R,c+9R]$ and control all signed secants of width $t$ in it by (6). At a step we control every secant of width $2s$ in the current interval $[a,b]$, using columns $a,\dots,b-1$. If width $s$ is present, any witness gives a type $(s,y)$ with $\sigma y/s\in J_C$, because the square endpoints form a secant of width $2s$. Record this type and stop for $d$.

Otherwise, trim $s+2m+2$ indices at each end. For every centre $i$ in the trimmed interval, the second differences of $F$ at width $s$ at both $i$ and $i+1$ are strictly positive. Indeed, the admissible range is $[a+s,b-1-s]$. A negative sign at either centre would persist to one end, giving a negative interval of length at least $2m$. This contradicts $K_m*\Delta_s F=\Delta_s G>0$ at a centre of that interval, by (1) and (4). All arguments used here lie within $V_B$.

Take two columns $i,i+s$ in the trimmed interval with arbitrary heights. Extend by one more step of size $s$ on each side with any heights from those columns in the old interval. By Section 1 the three successive signed secant slopes are increasing. Their middle one is between the averages of the first two and the last two. Those averages are slopes of width $2s$ and belong to $J_C$, so the middle slope belongs to $J_C$ as well. This establishes the next step with width $s$.

The sum trimmed on each side before reaching $d$ is less than $t+13(2m+2)<R$, using $R\ge K/2$. Thus the original window $W_C$ still fits. The procedure must succeed at or before testing $d$, which was present there. Within a fixed cell any single recorded type can arise from at most 14 selected values of $d$, since its first coordinate equals $2^i d$ for some $0\le i\le13$.

## 8. Disjointness of slope intervals

First observe that two nonterminal cells $A,B$ admit the comparison

$$
g_A(x)\le (K_{m_B}*g_A)(x+m_B)
=(K_{m_A}*g_B)(x+m_B)\le g_B(x+m_B+m_A) \tag{9}
$$

whenever $[x-2(m_A+m_B),x+2(m_A+m_B)]$ lies in both interior regions. The equality is commutativity of the two smoothings applied to the first difference of $F$, and the inequalities follow from monotonicity on the respective regions. Likewise, using $x-m_B$ in place of $x+m_B$ gives $g_A(x)\ge g_B(x-m_B-m_A)$.

Fix a retained terminal cell $C$ of centre $c$ and length $R$. For each ancestor $A$ of length $U\ge2R$ we claim

$$
J_C\subset [g_A(c-r_U),g_A(c+r_U)],\qquad
r_U\le10R+2^{-15} U, \tag{10}
$$

with integer $r_U$. Start with $r_{2R}=10R$. Passing from $A$ to its parent $B$ take $r_{2U}=r_U+m_A+m_B$. This respects the radius bound since $m_A+m_B\le3\cdot2^{-17}U$. At either endpoint $x=c\pm r_U$ the distance to the centre of $A$ is at most $U/2+5U+2^{-15}U$, and the distance to the centre of $B$ is at most $U+5U+2^{-15}U$. Hence both inclusions in (9) hold, even after including the margin $2(m_A+m_B)$. Its two inequalities prove (10) by induction.

Now take two retained terminals with centres $a<b$ and put $s=b-a$. Let $S$ be the smallest power of two at least $s$, so $s\le S<2s$ and $S\le R_0$. By (5) the cells have nonterminal ancestors $A,B$ of length $S$, possibly the same cell. At this scale the radii in (10), denoted by $r_a,r_b$, are each less than $s/8$. The point $x=a+r_a$ has distance at most $S/2+s$ from either ancestor centre. Hence (9) applies and $x+m_A+m_B<b-r_b$. Strict monotonicity gives

$$
\max J_{C_a}\le g_A(x)\le g_B(x+m_A+m_B)
< g_B(b-r_b)\le\min J_{C_b}.
$$

Thus the retained slope intervals are pairwise disjoint, even across different terminal scales.

## 9. Counting

Every retained terminal of length $R$ supplies at least $R/(1400K)$ types whose signed slopes belong to its interval $J_C$. By Section 8, no two such terminals count the same type. Therefore

$$
T\ge\frac{R_0}{402\cdot1400K}
>\frac{n}{2^{10}\cdot402\cdot1400\cdot2^{18}}
>2^{-48}n.
$$

For $4\le n<2^{40}$ there is at least one square, since otherwise all adjacent letters differ and the first four form a square. This completes the proof.

The choice of scales, the selection of separated intervals and the count of widths all lose large factors. Obtaining the sharp bound would require avoiding those losses.
