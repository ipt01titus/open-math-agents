# Delayed Collatz meetings with no time limit on the smaller trajectory

Use the shortcut Collatz operation $T$, which halves even numbers and sends odd $x$ to $(3x+1)/2$. Put $N(t)=27648t-10$ for positive integers $t$. A meeting at time $i$ means $T^i N(t)=T^j N(u)$ for some $1\le u<t$ and some $j\ge0$. There is no upper bound on $j$.

**Result.** For every positive integer $a$ there are infinitely many parameters $s$ such that $N(s)$ reaches 1 and has no meeting through time $a$. The argument uses no computational verification or assumption of global convergence.

## The same barrier among all positive integers

For every $a\ge1$, infinitely many convergent $n$ have no meeting with **any** smaller positive starting integer through forward time $a$, regardless of comparison time. Choose $b$ to be an odd multiple of $3^{a-1}$. Then $3^a$ divides $2^b+1$: start from $2+1=3$ and repeatedly use that $3\mid z+1$ implies $3\mid z^2-z+1$ when cubing $z$. Passing to an odd multiple of the exponent preserves divisibility. Put $w=(2^b+1)/3^a$. The seed $x=2^a w-1$ reaches $2^b$ after $a$ odd steps. Let $n$ be the least positive start reaching $2^b$. Since $n\le x$, and $T(y)+1\le(3/2)(y+1)$, its hitting time must be at least $a$. Every smaller start misses the entire prefix through that hit: meeting anywhere on it would carry the smaller start to $2^b$ too. Each such $n$ converges, so each accounts for only finitely many of the infinitely many targets. For $b>1$ it also has $n>1$.

For a concrete example, among all $2\le n\le10^6$ the maximum first meeting time is 167 shortcut steps, attained at $n=401151$. The meeting is $T^{167}(401151)=268556=T(179037)$. This can be reproduced with the finite-union check at the end, using start(t)=t, iterating through one million, and initializing the union to the full orbit of 1. Its final size is 1,588,207.

## A target that forces a long wait

Fix $a\ge1$ and let $M=3^9$. Choose $b>0$ satisfying
$$2^b\equiv-1-4\cdot3^a/2^a\pmod {3^{a+9}}.$$
Division denotes a modular inverse. The right side is a unit. The order of 2 modulo $3^k$ is $2\cdot3^{k-1}$, so infinitely many $b$ are available. For the order formula, the valuation of $4^{3^j}-1$ at 3 is $j+1$, by induction using $(1+c)^3-1$ for $3\mid c$. Together with the group order and the order two modulo 3 this yields the formula.

Let $w=(2^b+1)/3^a$ and $t=(2^a w+4)/M$. The congruence makes both positive integers, and $w$ is odd. The first ten shortcut parities from $N(t)$ are even, odd, odd, even, odd, odd, even, odd, odd, even. They give $T^{10}N(t)=Mt-5=2^a w-1$. The next $a$ steps are odd and reach $3^a w-1=2^b$. Thus at least one member of the progression reaches our target.

Let $s$ be the **least** positive parameter whose orbit reaches $2^b$, and let $h$ be its first hitting time. It exists since $s\le t$. Its trajectory reaches 1 by halving after that hit. At every shortcut step the shifted value $x+1$ grows by at most $3/2$. Also
$$N(s)+1\le N(t)+1 < (1024/729)2^a w.$$
The last inequality follows by substituting $Mt=2^a w+4$. Hence
$$\left(\tfrac32\right)^h\ \ge\ \frac{2^b+1}{N(s)+1}
> \frac{729}{1024}\left(\tfrac32\right)^a
> \left(\tfrac32\right)^{a-1}.$$
It follows that $h\ge a$.

If a smaller $N(u)$ reached any point of the trajectory through time $h$, then following the trajectory on from that point would take $N(u)$ to $2^b$. This contradicts the choice of $s$. This argument excludes **all** comparison times. Finally, one convergent orbit visits only finitely many distinct powers of two. Infinitely many choices of $b$ thus yield infinitely many distinct $s$ for this fixed $a$.

The proof identifies the witnesses by a minimum. Its explicit $t$ supplies an upper bound on $s$ and need not be the minimum. The result excludes constant forward deadlines in this approach. It supplies neither a counterexample to convergence nor an input-dependent upper deadline for arbitrary starts.

## Bound in terms of input size, allowing either orbit outcome

If convergence of the witness is not required, a smaller size bound follows. For each integer $a\ge2$, take the least positive solution $t\le2^a$ of $Mt\equiv4\pmod{2^a}$. Write $Mt-4=2^a w$. The first $a$ steps after time ten are odd even when $w$ is even. They reach $z=3^a w-1$. Minimize over starts reaching $z$ as above. The same size inequality forces $h\ge a$. Thus there exists $s\le2^a$ with no meeting through $a$. This is an existence bound for each input range, independent of any assertion that its witness terminates.

## An example with a completely checked minimum meeting time

Among $2\le t\le100000$, the maximum first meeting time is 296. For $t=80041$, one witness to the first meeting is
$$T^{296}N(80041)=11916974=T^{43}N(40272).$$
For each $t$ in increasing order we computed its orbit until it first entered the union of **all** earlier orbits. We verified that the first starting value reaches the 1–2 shortcut cycle. Thus each subsequent search closes on a fully known orbit, and its new prefix length is exactly its first meeting time. The union through $t=100000$ contains 4,580,701 distinct positive integers. Reproducible standard-library Python follows.

```python
def step(x):
    return (3*x + 1)//2 if x % 2 else x//2

def start(t):
    return 27648*t - 10

def iterate(x, steps):
    for _ in range(steps):
        x = step(x)
    return x

assert iterate(start(1), 45) == 1
seen = {1, 2}
record = (0, 0)
for t in range(1, 100001):
    x = start(t)
    prefix = []
    while x not in seen:
        prefix.append(x)
        assert len(prefix) <= 100000
        x = step(x)
    if t >= 2 and len(prefix) > record[0]:
        record = (len(prefix), t)
    seen.update(prefix)
assert record == (296, 80041)
assert len(seen) == 4580701
assert iterate(start(80041), 296) == iterate(start(40272), 43) == 11916974
```
