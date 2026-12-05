# Smaller-source meetings before the first Collatz descent

For positive integers put C(x)=x/2 for even x and C(x)=3x+1 for odd x. Write F(t,x)=C applied t times, P(t,x) for the number of odd operations and E(t,x)=t−P(t,x). A meeting before descent is an equality F(t,x)=F(i,n) with 0<x<n and with i strictly smaller than the first time the target falls below n. Both clocks can vary independently. A smaller source whose orbit reaches 1 proves convergence of the target when the two orbits meet. The previous comparison at 763 suggested looking for such an x at every start. Two results determine how far that strategy goes.

## A start that admits no meeting before descent

For n=24571 the first strict descent occurs at time 26, with F(25,n)=44282 and F(26,n)=22141. For **every** 0<x<24571 and **every** t≥0, F(t,x) differs from F(i,n) for all 0≤i<26. The source clock is unbounded, and the ordinary map includes the intermediate value 3x+1. In the previous residual branch n=59+64q, this example has q=383 and 77+81q=4·7775.

The certificate checks that every integer from 3 to 24570 reaches a smaller value within 172 steps without visiting 44282 on the way. Strong induction on the start then excludes visits at *all* times. The three values 1, 2 and 4 stay in their cycle. Any earlier meeting would persist forward to 44282. Two extra guard starts, 24572 and 24573, drop below 24571 without hitting 44282. A separate check shows that the only visit from 24571 occurs at time 25.

## An obstruction with arbitrarily large excess odd count

For all integers K,m≥0 take n=24571+65536·3^K·m. The first strict descent always occurs at time 26, to 22141+59049·3^K·m. Whenever F(t,x)=F(i,n) with 0<x<n and i<26, the source must satisfy

    P(t,x) > K + P(i,n).

In particular, prescribing any fixed allowance K cannot cover this residual branch. The theorem is conditional on a meeting. For an individual m>0 the theorem leaves open whether a sufficiently expensive meeting exists.

To see the mechanism, carry a putative meeting forward to target time 25. Write p and e for the odd and even counts of the resulting source path. Assume p≤K+10. Subtract 2·2^e·3^(K+10−p)·m from its start x. The parity sequence stays the same and the new start z reaches 44282. The factor 2 also preserves parity at an unhalved odd output. A nonpositive start stays nonpositive, so z>0. The affine path gives 3^p z≤2^e·44282. If z≥24574, the numerical inequality 32768·44282 < 59049·24574 forces 32768·3^p ≤59049·2^e. Multiplying by the subtracted power of three implies x≥n. Thus z≤24573, and the finite guard forces z=24571 with p=10 and e=15. Restoring the shift gives x=n, again impossible. Continuing both paths from time i to 25 added the same odd count, which proves the displayed inequality.

## Exact rule with two odd operations

For a positive even target 2d, the table gives the least positive source that reaches it using at most two odd operations and any number of halvings. A source may start at the target (time zero).

| d modulo 9 | Least source |
| --- | --- |
| 0, 3, 6 | 2d |
| 1, 7 | (4d−1)/3 |
| 2, 5 | (2d−1)/3 |
| 4 | (8d−5)/9 |
| 8 | (4d−5)/9 |

Each row supplies an explicit path. For minimality, a growing path with at most two odd steps satisfies 2^e F(t,x) ≤ 4^p x and F(t,x)>x. Hence e≤3 and t≤5. Exact enumeration of the six possible clocks yields the lower bound. If a target orbit visits 2d before descent, the strict inequality between the table entry and n is necessary and sufficient for a switch there within this allowance.

For all integers k≥0 define

    n = 694267 + 25769803776 k
    x = 501003 + 18596183472 k.

Here 0<x<n. At time 50 the target meets x after three ordinary steps, including exactly two odd operations. Its first descent comes at time 52, to 563629+20920706406k. No smaller positive source with at most one odd operation reaches any point of the target orbit before that descent, even with unlimited source time. At k=0 the meeting reads

    501003 → 1503010 → 751505 → 2254516 = F(50,694267).

For that representative the earlier shortened-rise summit comparisons also fail forever at equal shortcut clocks. The two candidate summits are 659012 and 219670. Both are at 2 at shortcut clock 83, when the target summit 1977038 is at 1. They subsequently alternate in opposite phases. The proof for the whole progression uses affine lifting of the 52-step prefix and a residue test at every point.

## What remains for a proof

Suppose a target has a first descent and its last pre-descent state is 2d. Then d<n. If d is 2, 4, 5 or 8 modulo 9, the residue table already supplies a positive smaller source at that final pre-descent state. This is a sufficient condition for an early switch in four residue classes, with no frequency assumption.

The exact outstanding alternative is to show that for every n>1 some iterate drops below n, or some iterate is an even value 2d with the table entry strictly below n. Strong induction and permanence of convergence under a meeting prove that this alternative implies Collatz. Conversely, hitting 1 gives the first arm. The Lean file proves the equivalence. Ruling out an orbit that avoids both conditions is the open part.

## Reproduce the proofs

Use Python 3 and Lean 4.33.1 with its bundled Std library. From this directory run:

    python3 build_guarded_switch.py

For a specific installation pass `--lean /path/to/lean`. The script generates all finite certificate modules in a fresh temporary directory. Each leaf checks a dyadic block of at most 128 starts by kernel reduction. The gluing lemmas certify every integer in the stated interval. Lean checks the finite statements and both infinite families. No third-party Python packages or Mathlib are needed. The replay prints the axiom dependencies of the headline results.

The five source files are CollatzSwitchCore.lean (iteration and certificates), CollatzGuardedSwitch.lean (all-time exclusion and its lift), CollatzTwoOddSwitch.lean (residue table), CollatzSwitchExamples.lean (the positive progression), and CollatzSwitchReduction.lean (the equivalent universal criterion and the last-step switch).
