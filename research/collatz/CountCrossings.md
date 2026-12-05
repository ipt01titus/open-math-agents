# Weighted first crossings of a Collatz trajectory

Write C(y)=y/2 for even y and C(y)=3y+1 for odd y. Use ordinary time.
At time t let y=C^t(n), and count p odd operations and e halvings among the
first t operations. Thus p+e=t, and S=3^p/2^e is the slope of that prefix.
For odd y take (a,b)=(1,1). At even y=2d use this table.

| d mod 9 | a | b | source x reaching y |
|---|---:|---:|---|
| 0,3,6 | 1 | 1 | y |
| 1,7 | 2 | 3 | (4d−1)/3 |
| 2,5 | 1 | 3 | (2d−1)/3 |
| 4 | 4 | 9 | (8d−5)/9 |
| 8 | 2 | 9 | (4d−5)/9 |

The source is floor(ay/b). Its path to y has slope b/a, including the
length-zero path in the first row and at odd y. For example, in the last
row the path uses odd, even, odd operations. The source is minimal among
paths to an even y with at most two odd operations, by
[the earlier two-odd theorem](GuardedSourceSwitches.md).
Call ay<bn a *witness*. It gives a descent or a meeting with the orbit of
the positive integer x<n. Call a·3^p<b·2^e a *count crossing*.
Both tests include t=0.

## A pointwise bound on a false prediction

For every n>0 and every prefix staying at least n before time t, absence
of a witness at t implies, with Y=b·2^e and Z=a·3^p,

    3n(Y−Z) ≤ pY.

In particular if 3n(Y−Z)>pY, the prefix already contains a witness.
In the other direction every genuine witness is a count crossing, because
2^e y ≥ 3^p n. These implications allow repetitions. The prefix estimate is

    (3n−p)·2^e·y ≤ 3n·3^p·n.

It starts at equality. A halving preserves the inequality. On an odd step
the induction uses (3n−p−1)(3y+1) ≤ 3(3n−p)y for y≥n.
If p≤3n, multiply the estimate by a and use ay≥bn in the absence of a witness.
For p>3n the claimed gap bound holds directly.

For fixed p and row, take z=a·3^p and the least e with z<b·2^e. Write
Y₀=b·2^e. The worst sufficient starting size is
1+floor(pY₀/(3(Y₀−z))). Indeed Y/(Y−z) decreases for Y>z.
Take the maximum over the rows and all 0≤p≤P. It is 6,841 at P=150
and 7,800,542 at P=10,000. For the latter, p=9,618, a=2, b=9, e=15,242
attains the maximum. All calculations use integers.

**First-crossing theorem.** For every n>1, if its first count crossing occurs
by its 10,000th odd operation (including later halvings while p=10,000),
that very state has a genuine witness. Before the first crossing no descent
or witness is possible. The gap bound proves the assertion above the size
threshold. Below the threshold the supplied exact progression replay covers
all 7,800,540 starts in 131,353 leaves. In a leaf the start and current state
are affine in the same integer index. All indices follow the same prefix and
residue row. The two endpoint inequalities certify the entire leaf. The
latest first crossing in this finite part is at ordinary time 364.
The version with P=150 has a full Lean kernel certificate, including the
small starts. The larger P uses the Python integer computation for its finite
part and threshold maximum.

For the previously reported 314 survivors among 2≤n≤1,000,000 at horizon
129, all first crossings occur by p=110. In 236 cases the meeting precedes
the first descent; in 78 cases the first witness is a descent at the same
time. The longest case is n=667,375 with p=110, e=174, t=284.
Here y=848,188=3·282,729+1; the first descent occurs at t=285, to 424,094.

## An explicit deadline for every starting value and every proposed ceiling

Fix positive n and any integer B≥n. At **every** ordinary time t satisfying

    nt > 9B(B−n),

either the count test crosses at time t itself or some state in the closed
prefix from time 0 through t exceeds B. In particular every bounded orbit
has crossings at all sufficiently late times. For B=2n, a trajectory staying
at or below 2n through time 18n+1 has a crossing at that time.

To see the quantitative assertion, suppose all states strictly before t
are ≤B. Induction on the prefix gives

    (3B+p)·3^p·n ≤ 3B·2^e·y.

At an odd step the extra summand needed in the induction follows from
3^p n≤2^e y≤2^e B. A halving preserves the inequality. Absence of a count
crossing at t implies 2^e≤3^p, since a≤b. Thus 3B(y−n)≥pn. Moreover
2^e≤3^p≤2^(2p) gives e≤2p and t≤3p. In consequence nt≤9B(y−n);
if y≤B this contradicts the displayed deadline. Lean checks the whole
argument. For arbitrary t, the deadline refers to a count crossing.
The first-crossing theorem above identifies the stated range in which the
first occurrence guarantees a genuine witness.

## An all-time statement for every individual start

For **each** n>0 put R_t=(a/b)·3^p/2^e, taking the row from the state at t.
Exactly one of the following holds.

- The orbit is bounded. Then R_t tends to zero and the count test holds at
  every sufficiently late time.
- The orbit tends to infinity. Then R_t tends to infinity and the count
  test holds at only finitely many times, possibly none.

Indeed a bounded orbit eventually cycles, as shown below. On an unbounded
orbit the correction product V(n) below is finite. The exact prefix formula
gives n≤C^t(n)/S_t≤V(n). Therefore
R_t≥2·C^t(n)/(9V(n)). In particular every crossing occurs at a state
strictly below 9V(n)/2. An unbounded orbit is injective and eventually
leaves every finite interval. This proves the alternative individually,
including for starts that pass the earlier sieve. It gives no general
decision procedure for which alternative occurs at a specified start.

## An all-time criterion on each component

Two positive integers are in the same component if their forward orbits
intersect. For each n>0 the following two statements are equivalent.

1. The orbit of n is bounded.
2. Every positive x in the component of n has a count crossing at some finite time.

In particular, an individual start with no count crossing ever must tend
to infinity. Conversely, **each** unbounded component contains at least one
such start. It survives the earlier sieve at every horizon. Consequently
boundedness for all starts is equivalent to an eventual count crossing for
every survivor of the earlier finite sieve. To prove Collatz via this
criterion one must also exclude positive cycles other than 1,4,2.

**Bounded component.** Every member eventually reaches the same periodic
orbit. Around a period beginning at w>0 the affine formula is w=S·w+D with
D>0, since the period contains at least one odd operation. Thus S<1.
Repetition makes the prefix slope arbitrarily small. Since a/b≤1, a
crossing occurs, regardless of the initial transient.

**Unbounded component.** Every member tends to infinity and has no repeated
state. For a member x define the positive real number

    V(x) = x · product over odd inputs z on its future orbit of (1+1/(3z)).

Convergence follows from the estimate below. Directly from the recurrence,
V(Cx)=3V(x) at odd x and V(Cx)=V(x)/2 at even x, so V(C^t x)=S·V(x).
Also V(x)≥x. On any nonempty component V therefore attains a minimum:
the sublevel set through any one member is finite. Choose a minimizer m.
For each state y on its orbit the table supplies a positive source x in
the same component, whose path to y has slope b/a. Consequently

    V(x) = (a/b)·V(y) = (a/b)·S·V(m) ≥ V(m).

This is exactly the absence of a weighted count crossing at every time.
This argument chooses m within the entire component. Other members can
have early crossings.

**Reciprocal summability used above.** Here is an elementary estimate for
an injective orbit of the shortcut map T, with T(y)=(3y+1)/2 at odd y.
It suffices to bound its odd inputs, which coincide with the odd inputs
of the ordinary orbit. At shell [32^s,32^(s+1)), put k=5s.
If a value y in the shell has at most 3s odd operations in its next k
shortcut steps, then T^k(y)≤33·27^s. Indeed
T^k(y)=(3^p y+D)/2^k with 0≤D≤3^k−2^k by induction, and
(3/2)^5<27. Along this single orbit the images T^k(y) are distinct.

For the other values, each parity word of length k selects one residue
modulo 2^k. This follows by induction: the two lifts separated by 2^k
follow the same first k parities and their k-step outputs differ by the odd
integer 3^p. In one period the number of words with p>3s is at most
(1+3/2)^(5s)/(3/2)^(3s)=(3125/108)^s≤29^s, by weighting each word by
(3/2)^p. The shell contains 31 whole residue periods. Thus the orbit has
at most 33·27^s+31·29^s≤64·29^s values in the shell. Its reciprocal sum
is at most 64 times the sum of (29/32)^s. This also bounds the logarithm
of the product defining V. Prior context on trajectory sparsity and the
correction product: [Garcia and Tal (1999)](https://doi.org/10.4064/aa-90-3-245-250)
and [discussion of reciprocal summability](https://mathoverflow.net/q/513539).

## Verification

Run the following in this directory with Lean 4.33.1 on PATH. Only Std is
needed. The build directory may be removed afterwards.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out"
for mod in CollatzSwitchCore CollatzTwoOddSwitch CollatzCountCrossing CollatzCountCertificate CollatzFirst150 CollatzCountDeadline CollatzCountComponent; do
  lean -j1 -o "$out/$mod.olean" "$mod.lean" || exit 1
done
python3 count_crossings.py
```

The formal statements include the gap estimate, the unconditional ceiling deadline, the crossing height cap for an orbit with a bounded correction, the finite first-crossing
theorem through 150 odd operations, and the component obstruction given
injectivity and an integer upper bound on C^t(n)/S_t. The analytic estimate
above supplies that bound since C^t(n)/S_t is the initial segment of the
product defining V(n), including the factor n. The summability proof,
construction of V as a real product, and the
10,000-operation extension are presented separately from the Lean certificate.
The target that every positive orbit reaches 1 remains open. For context on
the classical unweighted coefficient stopping time, see [Rozier and Terracol](https://arxiv.org/abs/2502.00948).
