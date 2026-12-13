# A large fibre through a simple word for parallel width-four scans

13 December 2026 · [Ordered NAND recognition](https://lefttosolve.com/p/ComplexityTheory.P_ne_NP.R2.H3.R1.H2) · [Previous additive model](PNPNandAbelian.md) · [Collision-to-error lemma](PNPNandCollisionErrors.lean)

**Research note.** This is a proof on paper for a restricted model. The proof below has not been checked in Lean. The accompanying [finite checks](check_ordered_width4.mjs) test ingredients of the argument. The full streaming problem and P versus NP remain open.

## 1. Statement

Let $M=2^r$. For each length fix $1\le d=M^{o(1)}$ deterministic ordered read-once branching programs on the same $M$ input bits, in the same binary address order, each of width at most four. At each position each program applies one of two arbitrary maps of its state set according to that bit. Maps may depend on position and on the program. They may merge states. Initial states are arbitrary. Let $F$ be the tuple of final states. The programs do not read each other's states.

**Claim.** For all sufficiently large $r$, there exist a word $x\in\mathbb F_2^M$ and a linear space $V\subseteq\mathbb F_2^M$ with

$$
\operatorname{NAND}(i\mapsto x_i)=O(r^3),\qquad
\dim V\ge M^{1/256},\qquad
F(x+v)=F(x)\quad(v\in V).
$$

The NAND circuit is nonuniform with fan-in two, unlimited reuse and binary addresses. The implicit gate constant is absolute. The list of programs can depend on $r$ and can itself be nonuniform. No low-complexity claim is made about a basis of $V$.

Consequently, after seeing $x$, any set $T$ of fewer than $M^{1/256}$ raw coordinates can be kept fixed in a nontrivial collision. Impose $v_i=0$ for $i\in T$ on $V$. This costs at most $|T|$ dimensions. It covers adaptive probes whenever the tuple and the observed positions certify the entire state at the end of the block. There is no cost bound on deterministic decoding.

**Application.** Set $r=\lfloor\lambda n\rfloor$ with a sufficiently small positive constant $\lambda<1/2$. Then the simple word fits $\lfloor n^3/8\rfloor$ NAND gates and the pointers fit $4(r+1)$ bits. At the cut following $0^{31M}x$, suppose for every input the full state is determined by a fixed tuple of such programs plus at most $t<M^{1/256}$ individual coordinate values. Precisely, at each input there must be a set of at most $t$ positions such that agreement there and on the tuple suffices for equality of states, even for competitors outside the easy set. The claim gives a collision with an easy endpoint. The previously verified theorem `NandCube.collisionErrors` then implies at least $2^{\lfloor n/11\rfloor^2}$ distinct erroneous complete $2^n$-bit inputs at the code threshold $(n+1)^4$, for all sufficiently large $n$. This applies to every fixed polynomial number of components and probes. It also covers the reversible three-state example of the previous note.

**Limit of the application.** A single unrestricted state of $s$ bits may have $2^s$ values. Its transition may read all $s$ bits jointly. A bound on $s$ does not give the parallel structure above.

## 2. Three elementary tools

**Ordered products.** Write $D(G)$ for a sufficient length forcing a nonempty subsequence with identity product in its original order. In the terminology of [Godara, Joshi and Mazumdar](https://arxiv.org/abs/2408.13558), the least sufficient length is the ordered Davenport constant. We use the following elementary bounds.

* In $\mathbb F_p^a$ take $D=1+a(p-1)$. Otherwise the zero-sum indicator on Boolean selectors $z$ for a list of length $D$ is supported just at zero. Its polynomial $\prod_{j=1}^a(1-(\sum_i v_{ij}z_i)^{p-1})$ has degree $<D$, even after multilinearization. The unique multilinear polynomial for the singleton is $\prod_i(1-z_i)$, of degree $D$. Uniqueness follows by induction on the last variable.
* For $H$ normal in $G$, $D(H)D(G/H)$ suffices. In each of $D(H)$ successive blocks of length $D(G/H)$ choose a nonempty subsequence whose product lies in $H$. Apply the bound in $H$ to those products.
* From $S_3\supset A_3\supset1$ and $S_4\supset A_4\supset V_4\supset1$ we may therefore take

$$
D_3(a)=(a+1)(2a+1),\qquad D_4(a)=(a+1)(2a+1)^2
$$

for $a$ parallel copies. Here $V_4$ is the normal Klein four group and the factors have orders $2,3,4$ in the second chain, with the last factor elementary abelian.

Suppose a product has baseline letters $g_i$ and alternate letters $h_i$. Use multiplication in reading order. Put $R_i=g_{i+1}\cdots g_m$. Flipping a subset $J$ right-multiplies the baseline product by

$$
\prod_{i\in J}^{\longrightarrow}R_i^{-1}g_i^{-1}h_iR_i.
$$

This follows by cancelling consecutive suffixes. Thus in each consecutive packet of $D_w(a)$ available sites we can choose one nonempty set of flips preserving $a$ prescribed $S_w$ products. The products may ignore sites, and may contain fixed factors between sites. Treat ignored sites as identities. Each packet preserves its own contribution, so **every combination** of disjoint, ordered packet choices works. We call the resulting independent binary choices switches.

**Minimum mass for permutation products.** For independent random letters in a finite group $G$, each supported atom of each letter having probability at least $b$, every attainable product has probability at least $b^{|G|-1}$. At a step where the running support grows, the minimum mass drops by a factor at most $1/b$. Otherwise all translates of the previous support coincide, and averaging the translated distributions does not reduce the minimum. There are at most $|G|-1$ growth steps.

**A two-point observation.** A width-three ordered program whose transformation sends a fixed input pair bijectively to a fixed output pair on every assignment has affine orientation over $\mathbb F_2$. Label both pairs and encode the two bijections by a bit. At a cut take any two prefixes. Their two image pairs each have size two and intersect. Follow a common state through any common suffix. Whether the orientations differ depends only on which of the two input points reached the common state in each prefix. Thus the orientation difference is independent of the suffix. For each bit compare the two prefixes with all earlier bits zero and this bit respectively zero and one. Telescoping, replacing bits by zero from left to right, gives the affine formula. A switch acting at several consecutive layers can be treated as one binary letter by composition.

## 3. Preparing the input while keeping its circuit small

Use four states, padding unused ones. The rank of a map is the size of its image. At a candidate position at least one of the two available maps has rank below four. Candidacy depends on the particular program.

Randomly designate sites live with probability $p=2^{-\lceil r/4\rceil}$. Choose a fair exterior bit at each site. Four-wise independence of these pairs suffices. They have $O(r^3)$-gate samples. Take $\lceil r/4\rceil+1$ independent uniform quadratic Boolean polynomials including lower-degree terms, test the first outputs for all zeros and use the last output as the exterior bit. At any four distinct binary addresses one can separate each point from the other three by a product of two affine forms. The affine span of two distinct points over $\mathbb F_2$ is just those two. Use a first form zero on two and one at the designated point, then a second form excluding the remaining point. This proves independence by surjectivity of the evaluation map.

At an exterior (nonlive) site whose chosen map has rank below four, place a cut. Consider live candidate pairs with no cut strictly between them. For a given program, a pair with $l$ interior candidates has probability at most $p^2\min(1,4/l)$ of being such a pair, taking the minimum to be one for $l=0$. Conditional on the two endpoints being live, the interior cut indicators are pairwise independent with success probabilities at least $1/4$. Apply Chebyshev to their sum. Summing in candidate order, the expected number of offending pairs across all programs is $O(dMp^2\log M)=o(pM)$. Fix a sample leaving at least $pM/2$ live positions after removing one endpoint per offending pair. This follows by averaging live count minus pair count.

Within each interval between exterior cuts, including the two end pieces, at most one surviving live position is a candidate for that program. Join that candidate, when present, to every other surviving position in the piece. The resulting graph on $N$ vertices has at most $dN$ edges. There is an independent set $I$ of size at least $N/(2d+1)$, by taking the vertices earlier than all their neighbours in a random order and applying Cauchy–Schwarz. In particular $|I|\ge M^{2/3}$ eventually.

**Only the competitor uses $I$.** The baseline $x$ uses the exterior bit at every nonlive site and another word $Y$ at **every originally live site**, including all discarded positions. We will choose $Y$ with a small circuit. The complexity of computing membership in $I$ never enters the circuit for $x$.

### Compressing the four-state computation

Temporarily let $Y$ be fully uniform and condition on its values off $I$. For each program insert cuts also at all discarded live sites with actual rank below four. Every open piece between cuts now has only fixed permutations and varying permutation sites, or else has a single varying site and fixed permutations. Empty pieces are allowed. The graph property is inherited by subintervals.

At each cut label a three-element set containing its image. From one such set to the next, the intervening piece followed by the next fixed cut defines a transformation of three labels. Call this one **letter**. The prefix through the first cut and the part after the last cut are kept separately. If there is no cut, the entire computation is one end piece.

For a fixed program the random letters under this conditioning are independent, since their varying bits are disjoint. Each has a set of possible maps obtained by varying its $I$ sites freely. Every supported atom has probability at least

$$
c=2^{-23}.
$$

Indeed an interval of permutations has this bound by the minimum-mass observation for $S_4$. Restriction and postcomposition only combine atoms. A single varying bit gives at least $1/2$. Mark a letter **risky** when its support includes a map of rank at most two. All other letters always act by permutations of three labels.

## 4. A typical baseline for each component

The following parameters are deliberately loose. Logarithms without a subscript are natural.

$$
B=\lceil 2^{30}\log M\rceil,\qquad \eta=2^{-100},\qquad
K=\lfloor\eta B\rfloor,\qquad \delta=1/10000.
$$

A drop means an actual letter of rank at most two. Each stretch of $B$ successive risky letters in risky order contains at least $cB/2$ drops with probability $1-o(1)$ simultaneously in all programs. Indeed the conditional failure probability per stretch is at most $e^{-cB/8}$ by the Chernoff bound. There are at most $dM$ stretches.

A word of three-state maps has rank one exactly when it contains a rank-one letter or two rank-two letters with only permutations between them whose inclusive product has rank one. To check necessity, look at the first time the running rank falls to one. After any preceding rank-two letter the surviving pair is its entire image, provided rank one has not already occurred.

Consider these two types of reset intervals. Use one risky index for the first type, or two distinct risky indices for the second. Include at most $B$ interior risky letters. A reset requires the specified ranks above, including the permutation condition, and rank one for the inclusive product. For interval $J$ let $p_J$ be its conditional probability and call it feasible if $p_J>0$. Call a feasible interval compatible when it has at most $K$ actual interior drops. No condition on the actual endpoints is imposed by compatibility.

**Claim about the suffix.** With high probability, for each program there are at most $M^\delta$ compatible intervals ending strictly after the rightmost actual reset of these types. If there is no such reset, count all compatible intervals.

Here are the details. For a feasible pair, each specified endpoint map of a witnessing assignment has probability at least $c$. Conditional on every interior letter being a permutation, each supported permutation has probability at least $c$ in its own letter, and the product atom needed for the witness has probability at least $c^5$. Thus, writing $a_i$ for the probability that an interior risky letter is a permutation,

$$
p_J\ge c^7\prod_i a_i,\qquad a_i\ge c.
$$

Allowing up to $K$ failures costs a factor at most $\sum_{j=0}^K\binom Bj c^{-j}$ relative to $\prod_i a_i$. The resulting bound also holds for singletons. Consequently

$$
\Pr(J\text{ compatible})\le p_J c^{-7}(K+1)
\exp\!\left(B\eta\log\frac{e}{c\eta}\right)\le p_J M^{\delta/4}
$$

eventually. The last step uses $2^{30}\eta\log(e/(c\eta))<10^{-12}$.

Order feasible intervals by decreasing right endpoint. Take the initial segment through the first endpoint at which cumulative mass reaches $B^4$, including all ties. Take all intervals if the mass is smaller. Each right endpoint contributes at most $B+2$, so this segment has mass at most $B^4+B+2$. The expected number of compatible intervals there is at most $(B^4+B+2)M^{\delta/4}$. Markov's inequality bounds the probability of exceeding $M^\delta$ by $M^{-3\delta/4+o(1)}$.

If the threshold was reached, partition the chosen intervals into $O(B^2)$ classes disjoint within each class. For example use their length in risky indices and the residue of their first risky index modulo $B+2$. One class has mass $\Omega(B^2)$. Its disjoint events are independent, so the probability of no actual reset among the chosen intervals is at most $\exp(-\Omega(B^2))$. If one occurs, all intervals ending strictly later than the rightmost actual reset are in our segment. This proves the suffix claim, including after a union bound over $d=M^{o(1)}$ programs.

### Getting the same properties with $O(r^3)$ gates

The conditional estimates hold for every choice of the discarded bits. We transfer the **unconditional** tests to a simple word. No pseudorandomness conditional on those bits is required.

For each program, both required properties are tested while reading $Y$ once in order. Hardwire the program, $I$, live set and exterior values into this test. At a newly observed fixed cut, finish a letter. Accumulate its actual transformation and its finite set of possible transformations by allowing both choices at $I$ positions and the observed choice elsewhere. Remember the last $B+2$ risky letter types, the actual maps, and the actual and possible products on the intervening permutation stretches. These data take $O(B)$ bits since all alphabets are fixed. They determine all feasible, compatible and actual short resets ending at the current risky letter by finite set multiplication. A counter adds compatible intervals at each endpoint and is reset to zero whenever an actual short reset ends there, discarding ties. The final count is exactly the statistic just bounded. A flag records failure of the drop condition. With $O(\log M)$ bits for counters, the tests have width $W=M^{O(1)}$. The choices of probability cutoffs in the analysis are never computed by the tests.

For completeness, a nonuniform version of the [Nisan generator](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2013W/Nisan_PRG.pdf) suffices. Use a binary tree of depth $r$ on a seed of $b=O(\log M)$ bits. At each level pass $v$ to the left and $A_j(v)$ to the right, with the same affine binary map throughout that level. Output the first seed bit at each leaf. Choose maps bottom up. For any dyadic node and test, the child transition kernels over uniform child seeds are already fixed. For an entry of the parent kernel, averaging over a random affine $A_j$ gives the corresponding entry of the product of the two child kernels. Its variance is at most $2^{-b}$ because the images of distinct seeds are pairwise independent. With $\tau=M^{-4}/W$, choose $b$ large enough that $dMW^2 2^{-b}/\tau^2<1$. Chebyshev and a union bound permit choosing the level map with entrywise error at most $\tau$ for all its nodes and tests.

Maximum row $\ell_1$ error relative to fully uniform input is subadditive under multiplication of stochastic kernels. Thus the final error is at most $MW\tau=M^{-3}$ per test, starting with exact leaf distributions. Some seed passes all tests. Evaluating the path to one addressed leaf takes $O(rb^2)=O(r^3)$ NAND gates. Hardwire the maps and that seed. Combining $Y$ with the live indicator and exterior bit gives the required simple $x$.

## 5. Retaining many sites while touching few risky letters

All programs and the good baseline are now fixed. In the order of $I$, each risky letter occupies an interval of sites, possibly empty. For each program and each run of $B$ successive risky letters, we want to touch at most $K$ of its intervals. We prove that we can retain at least $M^{1/162-o(1)}$ sites meeting all these requirements. This selection concerns the partner only.

Set $D=2^{108}$. Restrict to the first $N$ sites of $I$, where $N$ is the largest power of $D$ not exceeding $|I|$. Thus $N\ge M^{2/3}/D$. Use the complete ordered $D$-ary tree on these sites. At every visited internal vertex retain two distinct children uniformly, independently at different vertices. Exactly $N^{1/108}$ leaves survive.

**Moment estimate.** If a subtree has $k\ge1$ consecutive nonempty colour classes of leaves, write $Z$ for the number of distinct colours seen below its visited root. Put $\gamma=\eta\log(2)/4$, $q(k)=e^{\gamma(k-1)}-1$ and $a=4/(e^\gamma-1)$. Then

$$
\mathbb E\,2^Z\le 2+a q(k).
$$

For one colour this is equality. For $k\ge2$, let $k_i$ be the child colour counts. We have $\sum_i(k_i-1)\le k-1$ by counting colour boundaries. Thus $\sum_i q(k_i)+\sum_{i<j}q(k_i)q(k_j)\le q(k)$ by expanding the product of $1+q(k_i)$. Induction and the two sampled children give the bound

$$
4+\left(4a/D+a^2/\binom D2\right)q(k)
\le 4+(a/2)q(k)\le 2+a q(k).
$$

Here $D\ge16+4a$. This also bounds colours hit in a list of disjoint intervals, since we may omit empty intervals and extend the others across gaps in order.

**Boundary trimming.** Put $H=(d+B+2)^6$. For each run let $R$ be the span length in the $N$ leaves from its first to its last nonempty risky interval, including gaps. Ignore empty runs. For this run declare ineligible every leaf of a participating interval at distance less than $R/H$ from another participating interval. There are at most $2BR/H$ such leaves, using integer distances starting at one. For each program the sum of the spans is at most $BN$, since the spans of sliding runs cover each position at most $B$ times. Across all programs at most $2dB^2N/H=o(N)$ leaves are excluded.

**Conditioning on one eligible leaf.** Fix an eligible leaf $j$ inside a participating interval and condition on its survival. On the spine to $j$ there is one retained sibling subtree per level. At most $3+\lceil\log_D H\rceil$ of these can meet another participating interval. A parent of length less than $R/H$ is too small. There are at most $1+\lceil\log_D H\rceil$ intermediate scales. When the child length is at least $R$, a relevant split requires a grid boundary strictly inside the span. Across such nested scales at most one split can do this, since the boundaries belong to the finest of these grids and a separating boundary cannot split the spine again.

Conditional on the identities of the siblings, their subtrees are independent. Among relevant siblings, count the nonempty participating colours in each as $k_i$. Their intervals are ordered and disjoint, so $\sum_i(k_i-1)\le B-1$. Apply the moment estimate in each, allowing one extra colour for the interval containing $j$. The conditional probability that more than $K$ participating colours are hit is at most

$$
2^{1-\eta B}(2+a)^{3+\lceil\log_D H\rceil}\exp(\gamma B).
$$

Because $\log H=o(\log M)$, this bound times $dB$ tends to zero. A leaf belongs to a participating interval in at most $dB$ runs. Delete every ineligible survivor, and for each oversaturated run delete the survivors **in its risky intervals**. The same conditional bound applies to each eligible leaf. Each original leaf survives the tree sampling with probability $N^{1/108}/N$. By expectation some choice leaves at least $(1-o(1))N^{1/108}$ sites. Denote this set by $J$. In every run at most $K$ risky letters meet $J$, as required.

## 6. Protecting resets and boundaries

Allow changes only on $J$. In each run of $B$ risky letters there is an actual drop whose letter does not meet $J$, since $K<cB/2$. Call such unchanged drops anchors. For a word with fewer than $B$ risky letters in total, protect the whole three-state word of that program as described below. In all other words any interval with fewer than $B$ interior risky letters can have at most $K$ touched interior risky letters by padding the run to $B$.

To **protect** an interval of letters, require that each risky letter retain its full transformation and that the product in each intervening stretch of always-permutation letters remain the same, also treating end stretches this way. This retains the full interval product. We will impose these requirements simultaneously, without fixing every bit in the interval.

For each program with at least $B$ risky letters, use the following rules.

1. If there is an actual short reset, protect one ending farthest to the right. Its product is constant as a map of states, so earlier history is irrelevant. Work on the suffix strictly after this interval. If there is none, use the whole sequence.
2. In that suffix protect every compatible short reset interval from Section 4. There are at most $M^\delta$. Here and below a short pair refers to at most $B$ interior risky letters.
3. No variant satisfying these protections can have rank one on the suffix. Otherwise take a single rank-one letter or a witnessing pair with only permutations in its interior. An interior of at least $B$ risky letters contains an unchanged drop. Therefore the witness is short. All actual interior drops would have to be touched, so there are at most $K$. This is a compatible feasible interval. Its protected product would already have rank one on the baseline, contradicting the choice of suffix. Indeed any rank-one interval contains a single or pair witness ending no later, and a long witness is impossible on the baseline as well.
4. Protect the portion before the first unchanged drop in this suffix and the portion after the last. Each has fewer than $B$ risky letters. If there is no such drop protect the entire suffix, which also has fewer than $B$ risky letters.

Every unchanged drop in the suffix has rank exactly two. Between two consecutive such drops the realized map takes the first image pair bijectively onto the next, including the right drop in the map. Failure would give a rank-one subinterval and hence a rank-one suffix. The two-point observation will apply once the remaining changes have been made into ordered binary switches.

The four-state end pieces are always protected separately. The total number of individual risky transformations and three-state permutation stretches to protect, including the small cases, is $O(d(B+2)(M^\delta+3))=M^{\delta+o(1)}$ or less.

## 7. Imposing the protections and counting dimensions

There are two levels of ordered group constraints.

**First level.** Protect every prescribed individual risky transformation and each four-state end piece. If the underlying piece has a single variable site with a possible nonpermutation, freeze that site. Otherwise preserve its $S_4$ product, which suffices even when followed by a fixed cut. There are at most $M^{\delta+o(1)}$ frozen sites and that many product constraints.

In the remaining sites of $J$, form successive packets of $D_4(a_4)$ sites, where $a_4$ is the number of four-state product constraints plus $2d$. Discard a final incomplete packet. For each packet impose the restrictions of the prescribed products to that packet, and in each component preserve the contributions to letters that also have available sites in other packets. At most two such letters cross a packet boundary in any one program. Each is a permutation piece before its final cut, because a single-variable piece cannot straddle. Use the ordered product bound to choose a nonempty flip set within each packet. If an incomplete tail is discarded, retain its original baseline letters. Preserving a piece in parts preserves the whole, since packets respect reading order. Positions outside the packets are fixed throughout. The switches so obtained preserve all first-level protections independently.

In every program each three-state letter is now constant or depends on a single switch. Switch indices on the nonconstant letters are nondecreasing. In particular several letters depending on the same switch can be combined when they occur in a product.

**Second level.** Each prescribed three-state permutation stretch is a product of binary choices in $S_3$ in switch order, possibly with fixed factors. If there are $a_3$ such constraints, group successive first-level switches in packets of $D_3(a_3)$ and repeat the ordered product argument. Again discard an incomplete tail. This enforces the second-level protections for every setting of the resulting switches. Every original site is unchanged or toggled by exactly one final switch. Their supports are nonempty and disjoint. The order property of the affected letters persists.

**Finishing the count.** Both $a_4$ and $a_3$ are at most $M^{\delta+o(1)}$, so the two packet losses are at most $M^{3\delta+o(1)}$ and $M^{2\delta+o(1)}$. There are at least

$$
M^{1/162-5\delta-o(1)}
$$

final switches. For each program the orientations of the bijective two-point fragments of Section 6 are affine functions of these switches. The composition of bijections of ordered pairs adds their orientation bits modulo two. Holding the total orientation fixed at its baseline value therefore imposes at most one homogeneous linear constraint per component. The initial pair is entered in the same state because the relevant prefix is protected, starting either at the beginning or in the fixed state supplied by a protected reset. The end piece is protected as well. Programs with a fully protected suffix impose no further constraint.

The common kernel loses at most $d$ dimensions. The embedding from switch settings into changes of input coordinates is linear and injective by disjoint nonempty supports. Since $1/162-5/10000>1/256$, the dimension claimed in Section 1 follows.

## 8. What is still missing

The argument handles noncommuting transitions and irreversible state merges. Two parts depend essentially on the width. The inexpensive ordered product bounds use the subgroup series of $S_3$ and $S_4$. The affine orientation argument uses intersection of any two pairs inside a three-element set. Four labels already allow disjoint pairs. The proof gives no corresponding estimate for a general polynomial-bit state with unrestricted interactions between its bits.

### Finite checks

Run `node check_ordered_width4.mjs` with no dependencies. The script enumerates all 531,441 length-four words over the 27 transformations of three labels. Exactly 374,625 have rank one and all agree with the single-or-pair witness test. All 1,327,104 two-site baseline, alternative and mask choices over $S_4$ satisfy the ordered suffix formula. The script checks the action on perfect matchings used in the subgroup series and the slack in the parameter inequalities.

It also tests the two-point argument at one cut. With three intermediate labels no pair of injective prefix maps admits both relative orientations across valid suffixes. With four intermediate labels exactly 24 ordered prefix pairs admit both. For instance the first bit can choose between two disjoint pairs and the second bit can swap only the second pair before both are mapped to the output pair. This computes the nonaffine orientation $b_1 b_2$. This example obstructs that proof step at the next width. It does not decide the large-fibre claim for width five.

The constants only serve the asymptotic proof. They give no practical small-input threshold. The finite checks cover algebraic steps and numerical slack. They do not verify the probabilistic argument or the complete theorem. No claim of priority or independent peer review is made.
