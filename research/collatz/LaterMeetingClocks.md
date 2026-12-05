# Finite deadlines for later Collatz meetings

Use ordinary Collatz time, counting each halving and each odd operation separately. A meeting for a start $n>1$ consists of a positive $x<n$ and indices $i,s$ with $F^i(n)=F^s(x)$. The target time is $i$, the source time is $s$. A strict drop is a meeting with source time zero. All bounds below concern actual positive integers.

## A uniform 271-step deadline on explicit residue classes

For a prefix let $p,e$ be its odd and even counts. Its affine lift changes the endpoint by $2\cdot3^p v$ when the starting point changes by $2\cdot2^e v$. The extra factor two permits a final unhalved odd move. Suppose a target prefix with counts $p,e$ meets a smaller source prefix with counts $b,f$. Put

$$
 U=2^{e+1}3^{\max(b-p,0)},\qquad V=2^{f+1}3^{\max(p-b,0)}.
$$

The lifted targets $n+Uq$ and sources $x+Vq$ meet at the same two clocks for every integer $q\ge0$. Their endpoint increments agree. If $V\le U$, all the sources remain smaller. Lean proves the general statement in `lift_meeting`.

The exact census of the first unrestricted meetings of all 999,999 starts from 2 through one million satisfies $V<U$ in every case when the earliest occurrence for the least smaller source is used. It gives maximum target time 271, maximum source time 268, maximum binary modulus exponent 167 and maximum ternary exponent 104. For a compact reproducible cover, retain only the rows with ternary exponent at most six. There are 9,865 distinct residue conditions. Their union has exact natural density

$$
\frac{67634036680256891123201020976320649141298008293520183}
     {68187820391310606551711119555210900565067188725088256}
=0.9918785538549889\ldots
$$

Every $n>1$ in this union has a meeting within those same two bounds. For $n>10^6$ the lift parameter is nonnegative. Every smaller input has already been checked directly. Density measures the set of starts satisfying this particular list of congruences. Additional starts can meet by the same deadline. The program checks the exact fraction independently by counting ternary classes along binary prefixes and by reversing binary digits and taking interval unions. It uses no orbit height assumption.

### Combining the source classes with an actual direct drop

Allow either a certified source meeting or a strict direct descent by ordinary time 271. The union of the two tests has natural density

$$
 \frac{68187482854516032871326780949810662379084789029195655}
      {68187820391310606551711119555210900565067188725088256},
$$

about **99.9995049896%**. To verify the direct part, combine the odd operation with its mandatory following halving. After $k$ such shortcut-map steps (each step includes exactly one halving), let $p$ count odd operations. Ordinary time is $k+p$. For each of the $2^k$ parity words, the endpoint is $(3^p n+A)/2^k$ with fixed $A\ge0$. Every word occupies one class modulo $2^k$. This correspondence and the affine formula are proved in [InputClock.md](InputClock.md). When $3^p<2^k$, every sufficiently large member of the class descends. For an individual input the algorithm can check the actual inequality. If $3^p\ge2^k$, a strict drop at this vertex is impossible. A final unpaired odd operation increases the state. Since the budget is fixed there are finitely many relevant words and hence only finitely many small discrepancies between the multiplicative test and actual descent.

The conditional proportion still lacking a multiplicative descent at the deadline can be evaluated by a finite recurrence. From a surviving prefix $(k,p)$ split with weights $1/2$ to $(k+1,p)$ and $(k+1,p+1)$. A child over the time budget contributes one. A child within time with $3^p<2^k$ contributes zero, using its own counts. A surviving child exactly at the deadline contributes one. This follows from the binary parity correspondence. The miss fraction at the root is $614186405300239234404205068374776599533422011/46768052394588893382517914646921056628989841375232$.

To compute the overlap, weight each newly covered binary and ternary class by the conditional fraction of direct misses for that binary prefix. The ternary coordinate is independent of every finite binary continuation by the Chinese remainder theorem. The extra density certified by the source rows is $557946984354068419422725589452238299720033399437/68187820391310606551711119555210900565067188725088256$. Adding this to the direct-hit density gives the displayed fraction. The program cross-checks the recurrence against exhaustive ordinary-step simulation for deadlines through twelve. The theorem concerns the union of these explicit tests. Some of its survivors can have other short witnesses.

**The first failure.** The least integer whose first unrestricted target meeting takes more than 271 steps is $1,027,431$. Its first meeting is at time 297, at $1,239,478=3\cdot413,159+1$. Every earlier meeting would lead to the time-296 vertex $2,478,956$. As an independent exclusion the program checks that each smaller start from 2 on avoids that vertex through its first strict drop. Strong induction and the cycle at 1 exclude it at all source times. The least-start claim uses a separate exact forward census.

## A later deadline and the cost of improving it

For every $q\ge0$, the target $N=27+2^{59}q$ meets $X=15+2\cdot3^{36}q<N$ at target time 95 and source time one. Both reach $46+2\cdot3^{37}q$. Put $q=3^a h$. If a smaller source reaches any earlier target, its odd count must exceed the target odd count by more than $a$. Hence for $a\ge47$ the least possible common bound on the two ordinary clocks is exactly 95. The proof uses the fact that at most 47 odd moves fit in 94 ordinary steps. An earlier meeting can exist if the source is allowed to run longer. Indeed the [first-image progression theorem](FirstImageMeetings.md) supplies an infinite subprogression at each depth with a meeting at target time one. For $a\ge1$ these targets are multiples of three, so target time zero is impossible.

Here is the obstruction. Extend an earlier proposed meeting along the shared tail to target time 94. The difference between the two odd counts is unchanged. The representative 27 has reached 92 with 37 odd operations and 57 halvings. The lifted terminal value is $92+4\cdot3^{37+a}h$. If the extended source has $p\le37+a$ odd operations and $e$ halvings, subtract a multiple of $2^{e+1}$ from the source to get an integer $z$ reaching exactly 92 with the same counts. It is positive because nonpositive inputs stay nonpositive. The slope inequality gives $3^p z\le92\cdot2^e$. If $z\ge30$, then $2^{59}3^p\le4\cdot3^{37}2^e$, so lifting $z$ back adds at least as much as lifting 27. The proposed source would be at least $N$. Among the positive $z<30$, only 27 can ever reach 92, uniquely at time 94. Lifting that path gives precisely $N$, again impossible. Lean checks the finite exclusions, arbitrary source times and the transfer back to earlier meetings.

The same projection gives an infinite obstruction at the newly located failure of 271. For $N=1,027,431+2^{183}3^a h$ and $h\ge0$ the target reaches $1,239,478+2\cdot3^{115+a}h$ at time 297, from the smaller one-step source $413,159+2\cdot3^{114+a}h$. At the representative's time 296, the vertex is $y=2,478,956$ with 115 odd moves and 181 halvings. Any earlier meeting with source odd excess at most $a$ would project to a positive source $z$ reaching $y$. For $z\ge1,027,434$ the lifted source would be at least $N$, because $y2^{181}/3^{115}<1,027,434$ and the same slope inequality applies. The census and strong induction exclude all $z<1,027,431$. The three remaining sources $1,027,431$, $1,027,432$ and $1,027,433$ are checked through their first visits to 1; only the first reaches $y$, uniquely at time 296. This gives back $N$ itself. Thus for **every** $a\ge148$ the least common budget for the two clocks is exactly **297** on the entire progression. Earlier target meetings with a much longer source remain possible. This 297-step lift uses the integer certificate and the same mathematical projection argument; the Lean instance concerns 95.

## An exact first time at 1 derived from the input

Select the following decidable subfamily of the binary progression. Test whether

$$
 1+\frac{3^{37}q}{23}=2^k
$$

for a nonnegative integer $k$. Then $F^{95}(N)=46\cdot2^k$. It takes exactly $k$ halvings to reach 46 and another 16 steps to reach 1. No earlier visit to 1 could precede the visit to $46\cdot2^k$, since the former traps the orbit in the cycle $1,4,2$. The identity $3^{37}q=23(2^k-1)$ gives $16\cdot2^k\le N<32\cdot2^k$. The first visit to 1 is therefore **exactly** at $\lfloor\log_2 N\rfloor+107$. For each $a\ge0$ the exponent $k=2\cdot3^{36+a}$ provides a positive $q$ divisible by $3^a$, since $4^{3^{36+a}}-1$ is divisible by $3^{37+a}$. These $k$ are distinct. This gives infinitely many certified odd inputs without a prior orbit bound.

## What a deadline for all inputs would establish

Let $B(n)$ bound the target time for every $n>1$, allowing arbitrary finite source times. A first visit to the cycle then occurs by $S(n)=\sum_{j=2}^n B(j)$. By strong induction the smaller source reaches the cycle within $S(n-1)$. If it meets the target after entering the cycle the target has entered by time $B(n)$. Otherwise the shared tail takes at most $S(n-1)$ further steps. From the cycle at most two steps reach 1. Thus $S(n)+2$ is an explicit time-to-one bound from any such computable $B$. Conversely, if all starts reach 1, simulating until the first strict drop is a total algorithm producing a target deadline. Establishing its termination on the surviving inputs is the unresolved part.

## Reproduction

The statements about the infinite progressions, cost obstruction, exact time to 1, prefix-sum implication and general two-clock lift are checked in [CollatzLaterMeetingClock.lean](CollatzLaterMeetingClock.lean). Build the dependencies as in [FirstImageMeetings.md](FirstImageMeetings.md), then run

    lean -j1 -o "$out/CollatzLaterMeetingClock.olean" CollatzLaterMeetingClock.lean
    python3 later_meeting_cover.py --check-first-miss
    python3 later_meeting_cover.py --start 1027431

Use Lean 4.33.1 with the build directory in LEAN_PATH. The million-start catalogue, its density and the least failure of 271 use exhaustive integer calculations in [later_meeting_cover.py](later_meeting_cover.py).

The optional start query returns both clocks, the smaller positive source and the shared value when certified. It reports an inconclusive result on uncovered inputs.
