# When conditional marginal counts determine a width-three scan

Research continuation for ComplexityTheory.P_ne_NP, following [the marginal-deficit note](PNPScanMarginalDeficit.md). A scan is an explicit deterministic width-at-most-three branching program that reads every physical coordinate exactly once in its own fixed order. All inputs below are uniformly distributed when computing a density. Call a density *unchanged through order* $t$ if fixing any at most $t$ coordinates to any values preserves it exactly. For a Boolean function this property is called correlation immunity of order $t$. [Background on correlation immunity and orthogonal arrays](https://www-rocq.inria.fr/secret/Pascale.Charpin/crypto-cccs-91.pdf)

## Exact classification at the maximum on odd lengths

Let $m=2\ell+1$, $\ell\ge1$, and suppose a scan accepts one quarter of all words. Its density is unchanged through order $\ell$ **if and only if** there are two constants $a,d$ such that, in its read order $(x,s,y)$ with $\ell$ bits on each side of the middle bit $s$, it accepts precisely when

$$
 s=\operatorname{parity}(x)\oplus a,\qquad
 s=\operatorname{parity}(y)\oplus d .
$$

Thus there are exactly four such languages **in each fixed read order**, including at length three. Two extremal scans, even in different orders, give at most four binary linear equations. Gaussian elimination computes the exact common count and one common word, or certifies emptiness. The class itself is recognizable in polynomial time without enumerating pins. Build the four templates in the scan's order, test each for equivalence by a synchronized product of at most nine states and retain the matching equations. Given rank $r$ of a consistent combined system, the count is $2^{m-r}$.

**Why this is the maximum.** If enough pins are allowed to fix either side of a balanced cut, then every prefix has a suffix acceptance set of density $1/4$ and every suffix has an accepting prefix. At most three distinct reached states supply the suffix sets. Their union has density at most $3/4$, a contradiction. Thus $t<\lceil m/2\rceil$ at width three and density one quarter. The odd templates attain this bound. Their two check masks have weights $\ell+1,\ell+1$ and their sum has weight $2\ell$. Fixing $\ell$ coordinates leaves the two equations independent on the remaining coordinates, so the density is exactly one quarter on every such subcube. At even lengths $2L$, requiring even parity on each of two disjoint $L$-bit blocks also attains the bound $t=L-1$. The four-template classification here is for odd length only.

**Proof of necessity.** Write $K=2^{\ell-1}$. Fix the first $\ell$ bits $x$. The corresponding row of the Boolean matrix indexed by $x$ and $(s,y)$ has $K$ ones among its $4K$ columns. There are at most three distinct rows because the scan has at most three reached states at this cut. At least one column is altogether zero. Let $n(s,y)$ count the accepting prefixes of a column. Columns differing in one bit have counts summing to $K$, by pinning their other $\ell$ coordinates. Starting at a zero column and flipping bits shows that all counts alternate between zero and $K$ by suffix parity. Thus the only nonempty columns have $s=\tau(y)=\operatorname{parity}(y)\oplus d$ for some $d$. Each nonempty column is accepted by exactly half of the $2K$ prefixes.

Now cut immediately **after** the middle bit. For each $s$ there is a mixed column of colour $s$, so at least two distinct states can be reached with that middle bit. These two sets of reached states overlap because the width is three. Any shared state rejects every suffix: acceptance from that state would require the same $y$ to have both colours. Each colour needs a live state, and the two live states are distinct. This uses all three states. The single live state for each colour accepts every suffix of that colour since every such column has positive mass. For a given $x$ write $g_s(x)$ for whether its branch with middle bit $s$ reaches the live state.

For fixed $x$, each live branch contributes $K$ accepting suffixes and the row has mass $K$. Exactly one middle bit is live. Fix the middle bit to zero and fix $\ell-1$ prefix bits. The two possible prefixes together must give $K$ accepting suffixes, again by the order-$\ell$ assumption. Consequently $g_0(x)$ toggles on every edge of the prefix cube. Connectedness now forces the live choice of $s$ to be $\operatorname{parity}(x)\oplus a$. This gives the other equation.

## One order below the maximum, affine structure can already fail

For every $\ell\ge2$ take two disjoint blocks of length $L=\ell-1$ and three control bits $z_1,z_2,z_3$. Require the two block parities to equal $P=z_1$ and $Q=(z_1\lor z_2)\oplus z_3$, respectively. Reading the first block takes two parity states. On $z_1$ check the first equality and remember $z_1$ or enter the dead state. Apply OR on $z_2$, XOR on $z_3$, then check the second parity, always preserving the dead state. This is a single width-three scan on $2\ell+1$ bits.

With at most $L$ pins, either both blocks have a free bit, or one entire block is fixed and every control and every bit in the other block is free. In the latter case both $P$ and $Q$ individually have fair marginals. In all cases the density remains $1/4$. Pinning the first block to zero and $z_1$ to one makes the density zero. The immunity order is exactly $\ell-1$. The language contains zero and two words with respective $(z_1,z_2,z_3;u,v)$ equal to $(1,0,0;1,1)$ and $(0,1,0;0,1)$, where $u,v$ are the block parities. Their XOR has $(1,1,0;1,0)$ and is rejected. Thus the acceptance set cannot be the solution set of any system of affine binary equations. This counterexample by itself gives no decision-time lower bound at additive gap one.

## Marginals arbitrarily close to the extremal order can hide SAT

Start from an arbitrary pair of three-state scans on $h$ bits, with Boolean outputs $a,b$. The project's [parsimonious occurrence compiler](scan_unique_isolation.py) supplies such pairs for 3-SAT: one scan checks the clauses and one checks that occurrences of each variable agree. Append disjoint blocks $U,V$ of $L\ge1$ fresh bits and denote their parities by $u,v$.

| Scan | Extra conditions for acceptance | Order of extra blocks |
| --- | --- | --- |
| A | $u=1-a$ and $v=0$ | $U,V$ |
| B | $v=1-b$ and $u=0$ | $V,U$ |

Each scan accepts one of four parity pairs for **every fixed core word**. They accept jointly precisely when $a=b=1$ and $u=v=0$. Any restriction leaving at least one free bit in each block has both individual densities exactly $1/4$, even if the entire core is fixed. Two chosen free bits give a bijection between the four possible parity pairs for each assignment to the remaining bits. Thus every restriction of order at most $L-1$ gives exactly the same two individual counts, up to the known size of the subcube. A fully pinned other block of odd parity can force rejection, so the common guaranteed order is exact. The global common count equals the core common count times $2^{2L-2}$.

All rows really have width three. In the first appended block track the old answer's required parity with two states. At its end a failed check enters the dead state. In the other block use two live parity states and the dead state. The two scans can read the blocks in opposite orders.

For odd lengths take $h$ odd, appending a bit required to be zero by both scans if needed. Then $m=h+2L$, $\ell=(m-1)/2$ and the gap from maximum immunity is precisely $(h+1)/2$. For any fixed $\varepsilon>0$, choose a fixed integer $c>1/\varepsilon$ and $L=(h+2)^c$. This is still a polynomial construction, while $(h+1)/2\le m^\varepsilon$. Thus deciding common-word existence remains NP-hard under the promise $t\ge\ell-m^\varepsilon$, with the same exact quarter density on both sides. A common word is a polynomially checkable yes-certificate. This result leaves the complexity for a fixed positive additive gap open here.

There is also an unconditional lower bound for a particular search rule. Suppose a coordinate-splitting decision tree covers a NO instance and may terminate a branch only when a marginal vanishes, the scans are complementary there, or the local deficit is at most $K_0$. At depth $j\le L-1$ both marginals are positive and the deficit is exactly $2^{m-j-1}$. For $K_0<2^{m-L}$ all branches must split at least $L$ times. The tree has at least $2^L$ leaves, even when its coordinate choices depend on the scan descriptions and previous answers. This argument counts leaves in a tree. Algorithms can also use a small shared computation graph, inspect the rows, or test parity equations directly. No bound on the runtime of those algorithms follows.

## The same obstruction with densities close to one half

Optionally add $k\ge1$ further $L$-bit blocks. Interpret each block by its parity. On a nonzero low guard parity overwrite the current answers with (reject, accept). On an odd final high guard parity overwrite them with (accept, reject). All-even guards preserve the quarter-density construction. The last high guard has priority. Each overwrite needs only three states: if the old answer already equals the overwrite value it can stay fixed. Otherwise track the block parity in two states and choose the old or new answer at the end.

On every subcube leaving one bit free in each of the $k+2$ blocks, all block parities are independent fair bits conditional on any core word. The marginal densities throughout are

$$
 p_A=\tfrac12+2^{-k-2},\qquad p_B=\tfrac12-3\,2^{-k-2}.
$$

The high guard is odd with probability $1/2$. The all-even guard event has probability $2^{-k}$ and preserves each density $1/4$. The remaining event selects only B. A common word requires an accepting core and even parity in every block, so the number of common words is multiplied by $2^{(k+2)(L-1)}$ over the core. For $L=k=h+2$ the explicit length is quadratic in $h$, both densities are within $2^{-\Theta(\sqrt m)}$ of one half and both remain exactly unchanged after any $L-1=\Theta(\sqrt m)$ individual pins. Common-word existence still encodes 3-SAT. This joins the near-half construction to an obstruction against conditioning, which the [earlier marginal result](PNPScanMarginalDeficit.md) did not impose.

## Verification and scope

[Finite counts and width obstruction in Lean](PNPScanConditionalMarginals.lean) · [Odd cut rigidity in Lean](PNPScanMiddleParity.lean) · [Executable constructions and solver](scan_conditional_marginals.py) · [Reproduction tests](check_scan_conditional_marginals.py)

The Lean theorem **odd_cut_rigidity** proves the two-equation form for arbitrary finite exterior blocks from the three pin-count identities, the two width-three cuts and the connected parity-labelled cube graphs used above. The first module checks the free-bit parity and counting identities, the width lower bound and the complementary guard invariant. The specialization from coordinate restrictions to the cut identities, the table compiler and its complexity bounds are justified above. The full P-versus-NP target is open.

Using the project's Lean 4.33.1 Lake environment, compile the two modules in the order linked above, adding their output directory to LEAN_PATH, then run leanchecker on both modules. In the research directory run **python3 -B check_scan_conditional_marginals.py**. The tests cover 20,880 direct word comparisons, 2,206 conditional count comparisons on the CNF transformations, and 20,486 identical conditional profiles on explicit yes/no pairs. The fixed-order classifier was checked exhaustively at lengths three and five: among all 16 and 614,656 candidate row tables with the required individual row sizes, respectively, exactly four functions survived the necessary width and pin tests, matching the four templates. Finally, 192 mixed-order scanner pairs were checked for exact count and witness against direct enumeration.

The one-order-below construction passed 7,788 subcube checks for lengths 5, 7, 9 and 11, plus exact rejection and XOR nonclosure witnesses at each length.
