# A nearby smaller start with an input-dependent meeting deadline

Use $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$. The two trajectories in each certificate reach the same value **after the same number of steps**.

**Result.** Write $N(t)=27648t-10$. Put $d=\lfloor\log_2 t\rfloor$ and $k=\lceil256\ln(d+2)\rceil$. With at most $O(X\log\log X/\log X)$ exceptions among $2\le t\le X$, some $1\le u<t$ satisfies
$$t-u\le d,\qquad T^{10+2k}N(u)=T^{10+2k}N(t).$$
For ordinary starts $t$ and $u$ the same conclusion holds, with clock $2k$. This gives an explicit input-only deadline and a small set of possible comparison starts for the covered parameters. The bound leaves enough exceptions to contain a least counterexample to Collatz.

**Finite instance.** In every interval of $2^{2000}$ consecutive positive parameters, more than 99.65% have a smaller parameter within $10^8$ and a synchronized meeting by step 2010. The comparison parameter may lie to the left of the interval. These are counts of integers, with no probabilistic assumption about an infinite Collatz orbit.

## Exact certificates from parity words

Treat either $z(t)=t$ or $z(t)=Mt-5$, $M=19683$, setting $M=1$ in the first case. Direct application of the parity sequence even, odd, odd, even, odd, odd, even, odd, odd, even gives $T^{10}N(t)=19683t-5$ for all positive $t$. In both cases the $z(t)$ comprise the entire positive part of their residue class modulo $M$.

For a word of $s$ parities containing $h$ odd steps, set $A=0$ initially. At an odd step in position $i$ (starting at zero), replace $A$ by $3A+2^i$. At an even step leave it unchanged. The resulting endpoint is
$$T^s z=(3^h z+A)/2^s.$$
Each word occurs for precisely one starting residue modulo $2^s$. After each specified parity the image on its binary residue class has odd stride, so precisely one of the two lifts gives the next parity. Equivalently, for a specified word and integer endpoint $y$, an integer solution of $2^s y=3^h z+A$ has exactly that word: the formula fixes the unique starting residue modulo $2^s$. If $y>0$ the solution is positive, as both legal inverses preserve positivity.

Group words by $h$ and the residue of $A$ modulo $M3^h$. In one group, a larger numerator $A'$ gives a smaller parameter for the same endpoint, at distance $(A'-A)/(M3^h)$. This works for **every** parameter of the word. Conversely every smaller synchronized witness with the same odd count corresponds to such a numerator. Different words of the same odd count have distinct numerators by uniqueness of the binary residue. Thus sorting each group by numerator gives an exact test: the next larger numerator gives the closest smaller parameter subject to the same odd count. Other meetings may also exist. A success at time $s$ persists at every longer time, including equality of the odd counts.

## Counting words with a bounded numerator

In any $2^{2k}$ consecutive parameters the $2k$ parities of $z(t)$ take every possible value once since $M$ is odd. Fractions below can therefore be calculated using independent fair bits over this finite length. Put $E_s=A/2^s$. At an even step $E$ goes to $E/2$, and at an odd step it goes to $(3E+1)/2$.

Let $F_s$ mean that the exact test has no witness at distance at most $d$. For arbitrary $L>0$,
$$\Pr(F_s,\ E_s\le L)\le B_M(s)+(s+1)L/d,\qquad
B_M(s)=2^{-s}\sum_{h=0}^s\min\{\tbinom{s}{h},M3^h\}.$$
Indeed in a group all failing numerators below $2^sL$ are spaced more than $M3^h d$ apart. Count at most one per nonempty group plus $2^s L/(M3^h d)$ more. There are at most $\min(\binom{s}{h},M3^h)$ nonempty groups for odd count $h$. Summation gives the inequality. Splitting at $h=3s/5$ and using the fair-binomial Hoeffding tail above that split yields
$$B_M(s)\le b_M(s)=\tfrac32M(3^{3/5}/2)^s+e^{-s/50}.$$

## Why a typical word visits the bounded range often

Take $L=16$, $\delta=1/10$, and $V(E)=\sqrt{1+E}$. At an odd step $V$ is multiplied by $\sqrt{3/2}$. At an even step its multiplier is $\sqrt{1/2+1/(2+2E)}$. Thus the conditional mean multiplier is at most
$$\lambda=(1+\sqrt{3/2})/2$$
everywhere and at most
$$\rho=(\sqrt{1/2+1/34}+\sqrt{3/2})/2$$
when $E>16$. Set $\gamma=\rho/\lambda$ and $q=\rho\gamma^{-\delta}<0.98901$. Multiplying by $\gamma$ at each visit to $E\le16$ makes the one-step conditional mean multiplier at most $\rho$ everywhere.

Let $C$ count the visits $E_s\le16$ for $k\le s<2k$. Iterating the last inequality gives $\mathbb E[V(E_{2k})\gamma^C]\le\rho^k\mathbb E[V(E_k)]$. The mean of $E_s$ is $s/4$ by its recurrence, so concavity gives $\mathbb E[V(E_k)]\le\sqrt{1+k/4}$. Since $V\ge1$, the probability of $C<\delta k$ is at most $\sqrt{1+k/4}\,q^k$.

On $F_{2k}$ each earlier test also failed. If $C\ge\delta k$, at least $\delta k$ of the bounded-range failures just counted occurred. Adding their probabilities and dividing by $\delta k$ gives
$$\Pr(F_{2k})\le \sqrt{1+k/4}\,q^k+
\frac{b_M(k)+(2k+1)16/d}{\delta}.$$
For $M=19683$, $k=1000$ and $d=10^8$, this is below $0.003453$. For $k=\lceil256\ln(d+2)\rceil$ it is $O_M(\ln(d+2)/d)$. On a parameter shell $[2^j,2^{j+1})$ take $d=j$. For all sufficiently large $j$, the period $2^{2k}$ divides the shell length. Summing over shells gives the stated exception bound, also for cutoffs inside a shell.

## Reproducible small-clock result

For ordinary integer starts, exactly 6,966,495 of the 16,777,216 binary classes at time 24 meet the immediately preceding integer at that time with the same odd count. Allowing any of the preceding eight integers increases the number to 11,730,079. The following C++17 enumeration prints these and the analogous progression counts, in order of distance limits 1, 8, 64, 1024 and $2^{24}$. The first row uses ordinary integers and the second uses $N(t)$ with 34 total steps. All numerators fit unsigned 64-bit arithmetic at this depth.

```cpp
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    using Number = std::uint64_t;
    constexpr int steps = 24;
    std::array<Number, steps + 1> power_of_three{1};
    std::array<std::vector<Number>, steps + 1> by_odd_count;
    by_odd_count[0].push_back(0);

    for (int i = 0; i < steps; ++i) {
        power_of_three[i + 1] = 3 * power_of_three[i];
        // An even extension keeps its numerator. Append the odd extensions.
        for (int h = i; h >= 0; --h) {
            for (Number value : by_odd_count[h]) {
                by_odd_count[h + 1].push_back(3 * value + (Number{1} << i));
            }
        }
    }

    const std::array<Number, 5> limits{1, 8, 64, 1024, Number{1} << steps};
    for (Number stride : {1, 19683}) {
        std::array<Number, 5> found{};
        for (int h = 0; h <= steps; ++h) {
            const Number modulus = stride * power_of_three[h];
            auto& values = by_odd_count[h];
            std::sort(values.begin(), values.end(), [modulus](Number x, Number y) {
                if (x % modulus != y % modulus) return x % modulus < y % modulus;
                return x < y;
            });
            for (std::size_t i = 1; i < values.size(); ++i) {
                if (values[i] % modulus != values[i-1] % modulus) continue;
                Number gap = (values[i] - values[i-1]) / modulus;
                for (std::size_t j = 0; j < limits.size(); ++j) {
                    if (gap <= limits[j]) ++found[j];
                }
            }
        }
        for (Number count : found) std::cout << count << ' ';
        std::cout << std::endl;
    }
}
```
