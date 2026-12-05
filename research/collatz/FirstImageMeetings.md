# A smaller start can meet the first image hundreds of steps before descent

Write $F^i(n)$ for ordinary Collatz iteration and $P_i(n)$ for its odd-step count. A source $x<n$ meets the target at time $i$ if $F^t(x)=F^i(n)$ for some independent source time $t$. Both clocks count each tripling and each halving separately. All starts and sources are positive.

## Three exact first times on the same infinite progression

For every integer $k\ge0$, put

$$
n=2\,788\,008\,987+2^{447}(216+729k).
$$

| Event on the target orbit | First ordinary time |
|---|---:|
| A meeting with any smaller positive start, with no restriction on the source orbit | 1 |
| A witness from the [two-odd-operation source table](CountCrossings.md), which also allows direct descent | 720 |
| A strict drop below the starting value | 729 |

At the first image, the shortest source clock is exactly 16 and the least source odd count is exactly 7. A single source achieves both. For the larger progression $n=273+1458l$, take $x=191+1024l$. Then $F^{16}(x)=3n+1$ and $P_{16}(x)=7$. The representative follows

$$
191,574,287,862,431,1294,647,1942,971,2914,1457,4372,2186,1093,3280,1640,820.
$$

Before each move the lift has the same parity. The nine halvings and seven triplings change a source shift $1024l$ into a terminal shift $4374l$. Since $n$ is divisible by three, any path into $n$ consists only of halvings. A smaller source therefore cannot meet at target time zero. The three-time theorem follows by intersecting the progression above with the previous [exact descent](InputClock.md) and [weighted crossing](WaitingTimes.md) progressions. Here the index in the latter progression is $768+2592k$. Every genuine table witness implies its weighted crossing.

**Uniform lower bounds.** For *every* odd multiple of three, any smaller positive source reaching $3n+1$ takes at least 16 ordinary steps and at least seven odd operations. A reverse halving doubles the vertex. A reverse tripling is allowed precisely at a vertex congruent to 4 modulo 6 and sends $y$ to $(y-1)/3$. To exclude a shorter path, the checker starts from the progressions $n=3+6q$ and $y=10+18q$. If the next inverse branch depends on $q$ modulo 6, it splits into the six residue classes. Each surviving affine source has both constant term and slope at least their initial thresholds. For a growing path with at most six odd operations, $2^e y\le 4^p x$ forces $e<12$, so checking through time 17 excludes every such path. A separate replay through time 15 covers all odd counts. Lean checks the reverse recursion and both finite certificates.

## A uniform source clock on a subprogression of every odd progression

Take any positive odd progression $n=b+Mq$ with $M$ positive and even. Write $M=3^a U$ with $3\nmid U$. There is an infinite subprogression on which all starts admit a smaller source at their first image, with the *same* source time $t\le10\cdot3^a+3$. The theorem also applies to a progression of one prescribed odd binary word and any compatible auxiliary congruences.

To construct it, choose $0\le j<2\cdot3^a$ with $2^j(3b+1)+1$ divisible by $3^{a+1}$. Such a $j$ exists because 2 generates the units modulo powers of three. It is odd. The Lean proof uses the elementary exponent lift in [CollatzExcursionBarrier.lean](CollatzExcursionBarrier.lean). Write $p=2j+4$. Upon dividing $2^j(3n+1)+1$ by $3^{a+1}$, the coefficient of $q$ becomes $2^jU$, a unit modulo every power of three. Hence an explicit congruence on $q$ makes $2^j(3n+1)+1=3^p m$. Then

$$
x=2^p m-1,\qquad
F^{2p}(x)=3^p m-1=2^j(3n+1),\qquad
F^{2p+j}(x)=3n+1.
$$

The inequality $3\cdot 2^{j+p}\le3^p$ gives $0<x<n$. For the chosen $p$ it reduces to $48\cdot8^j\le81\cdot9^j$. The program can instead choose the least $p$ with this margin. Conversely, testing a given odd $n$ for these certificates is finite. Since $m\ge1$ and $x<n$, we have $2^p\le n$. The margin also forces $j<p$ because $(3/2)^p<2^p$. It suffices to test $1\le j<p\le\lfloor\log_2 n\rfloor$.

**A genuine failure of the first-image rule.** No smaller source reaches $3\cdot27+1=82$. The earlier [guard certificate](ExcursionBarriers.md) gives the first unrestricted meeting for 27 at target time 95. Nevertheless every congruence class of 27 modulo a power of two contains infinitely many starts from the exact 16-step row above. Written in terms of $n$, its source is $(512n-537)/729$. Substituting 27 gives $4429/243$. The loss of integrality explains why increasingly precise binary agreement cannot close this gap.

## How expensive an actual early meeting can be

Let $n$ be an odd multiple of $3^a$, with $a\ge1$. Every path from $0<x<n$ to its first image has more than $a+1$ odd operations and some vertex strictly above $3(a+1)n$. Both bounds apply to every source time. Combining this with the subprogression theorem gives actual first-image meetings with arbitrarily large required peak-to-start ratios. The target itself has taken only one step.

Set $D=3n$ and $J=a+1$. The last step into $D+1$ must be a halving, since an incoming odd step would first have to reach $n$. Trace backwards from $2(D+1)$ and compare it to a reference starting at $z=2$ with difference $\Delta=2D$. A backwards halving doubles $z,\Delta$. A backwards odd move replaces them by $(z-1)/3,\Delta/3$. For the first $J$ such moves the difference is integral and even. Consequently the reference is an integer of the correct parity at each inverse move. It remains positive: an inverse odd move has positive even $z\equiv1\bmod 3$.

If the actual path stays below or equal to $H$ and $u$ inverse odd moves have been followed, the invariant is

$$
D H z+uD\Delta\le H\Delta .
$$

Initially there is equality. A reverse halving scales both sides equally. On a reverse odd step with old difference $\Delta$, the inequality survives because $\Delta<H$ at that step. Before exceeding the budget the invariant forces $\Delta\ge Dz$, so the actual state $z+\Delta$ cannot be the smaller source. At the $J$th reverse odd move, $z>0$ gives $JD<H$. The Lean proof uses integer arithmetic throughout.

## What happens to the forward-deadline exceptions?

In $[2^{128},2^{129})$ there are at least **3,514,191,463,044,046,978** starts with all three properties below.

- The first unrestricted target meeting is at time one, achieved in exactly 16 source steps.
- There is no strict descent through target time 256.
- There is no two-odd-table witness through target time 256.

Adapt the [rotation construction](InputClock.md) by prescribing four initial odd shortcut pairs followed by $h=114$ shortcut letters with $p=96$ odds. At least $\lceil\binom{114}{96}/114\rceil$ different words keep $3^{p_i}/2^i\ge1$ at every continuation prefix, by rotation at a partial-sum minimum. Each word prescribes one odd residue modulo $2^{118}$. The interval contains $2^{10}$ members in each such residue, so at least one of them is 273 modulo 729. Oddness puts it in the optimal 16-step row. It is a multiple of three. Thus the four protected initial pairs and the continuation have no weighted crossing. Even if every subsequent step halves, protection extends through $8+\lfloor\log_2((9/8)6^{96})\rfloor=256$. This argument counts actual integers without a distribution assumption.

The bit-length descent test and the single-rise divisibility test leave a computable sufficient set. The file proves that convergence on this remaining set is equivalent to convergence on all positive starts. Every odd arithmetic progression contains an infinite subprogression removed by the first-image certificate. The previous density estimate gives natural density zero for the remaining set. Some integers, including 27, survive both finite tests.

The matching exponential order from the previous work persists. Write $u=\log_3 2$, $\gamma=1-(1-H_2(u))/(1+u)$, with $H_2$ binary entropy, and $L=\lfloor\log_2 n\rfloor$. There are $2^{\gamma L+O(\log L)}$ genuine misses of time $L$ in the two-odd table that nevertheless have their first unrestricted meeting at time one. Use the same length $K'$ and weight $\lceil uK'\rceil$ as in the earlier lower bound and impose $n=273\bmod729$ in each good binary class. The number of available representatives per class is at least $\lfloor 2^{L-K'-4}/729\rfloor$, which changes the logarithm by a bounded additive term. The earlier upper bound applies directly.

Even after excluding all single-rise divisibility certificates, the remaining set has the same exponent. In the previous good binary classes retain the starts divisible by three. For these a single-rise certificate requires $j=3\bmod6$ because $2^j(3n+1)\equiv-1\pmod9$. For each $j$ let $p_j$ be the least exponent satisfying the margin. All larger exponents give a subset of the same ternary residue modulo $3^{p_j-1}$. Among multiples of three the relative proportion of that residue is $3^{2-p_j}$. We have $p_3=8$ and $p_{j+6}\ge p_j+10$, since $(3/2)^{10}<64$. The sum of the relative proportions is therefore at most $3^{-6}/(1-3^{-10})<1/700$. In each binary class with $N$ representatives divisible by three, the loss from rounding the count is at most one per $j$. For any certified start in this interval, $j<p\le L$ for its actual exponent $p$. Hence only $O(L)$ values of $j$ occur. Thus at least $(1-1/700)N-O(L)$ remain in each class. Here $N$ grows exponentially in $L$, giving the previous lower exponent. These counts describe the finite tests. An unrestricted meeting outside this construction can still occur.

## An exhaustive finite check with unrestricted source times

Up to one million, the maximum first unrestricted meeting time is **271**, attained only at $401\,151$. Its orbit reaches $537\,112=3\cdot179\,037+1$ then. The first strict descent is one step later. Of the 314 earlier residuals through target time 129, 69 meet at time zero, eight first meet at time one, and 160 meet by time 129 inclusive.

The script processes the positive starts in increasing order and stores the least source for each visited vertex, including the full $1,4,2$ cycle. The first previously stored vertex is the earliest unrestricted meeting. This works even if the earlier source took arbitrarily many steps: its full future has already been covered. Every prefix in this range finishes. The union contains 2,168,611 distinct vertices. A second check excludes all visits to the record's time-270 vertex $1\,074\,224$ from smaller starts by checking their prefixes through first descent and using strong induction. Any earlier target meeting would subsequently visit that vertex.

From this directory with Lean 4.33.1 and Python 3, run

    out=$(mktemp -d)
    export LEAN_PATH="$out"
    for m in CollatzSwitchCore CollatzTwoOddSwitch CollatzResidualWord CollatzInputClock CollatzCountCrossing CollatzCountCertificate CollatzFirst150 CollatzWaitingTime CollatzExcursionBarrier CollatzFirstImage CollatzFirstImageMinimum; do
      lean -j1 -o "$out/$m.olean" "$m.lean" || exit 1
    done
    python3 first_image_meetings.py --row 273 1458 --csv meetings.csv

Lean checks the pointwise constructions, the universal modular result, the height barrier, the exact three-time family and the sufficiency equivalence. The counting results use the mathematical arguments above. The million-start census uses independent exact integer calculations. Convergence of a smaller source transfers to the target. No argument here proves convergence of every remaining start.
