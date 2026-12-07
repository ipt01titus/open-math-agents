"""Independent finite checks for the witness budget and the scanner specializations."""
from itertools import product
from random import Random

from scan_fixed_immunity_gap import quarter_immunity
from scan_witness_budget import (accepted, budget_hit, canonical_queries,
                                 planted_rank_pair, read_planted_word,
                                 run_program, runs, serialized)


def strings(length):
    return map("".join, product("01", repeat=length))


def guest(*instructions):
    code = []
    for item in instructions:
        op, dest = item if isinstance(item, tuple) else (item, None)
        code.append(format(op, "04b"))
        if dest is not None:
            code.append("1"*dest + "0")
    return "11" + "".join(code)


def check_tape():
    copy = guest((12, 4), 8, 2, (9, 0), 0)
    for n in range(6):
        for text in strings(n):
            clock = 4*n + 2
            assert run_program(copy, text, n, clock) == (text, clock)
            assert run_program(copy, text, n, clock-1) is None
    ops = guest(1, 4, (11, 4), 0, 8, 3, (10, 8), 0, 8, 5, (12, 12), 0, 6, 7, 0)
    assert run_program(ops, "10", 4, 30) == ("1001", 12)
    for code in [guest(1,8,0), guest((9,0)), guest((9,5)), "111111", "111", "11100111"]:
        assert run_program(code, "", 0, 40) is None


def check_budgets():
    # Independent schedule: run each description once, then compare its measured cost.
    scans = planted_rank_pair("1")
    text = serialized(scans)
    m = len(scans[0])
    B = 10
    costs = []
    for n in range(B+1):
        for program in strings(n):
            result = run_program(program, text, m, 1 << B)
            if result and accepted(scans, result[0]):
                costs.append(n + (result[1]-1).bit_length())
    assert costs
    for b in range(B+1):
        hit = budget_hit(scans, b)
        assert bool(hit) == (min(costs) <= b)
        assert sum((1 << l)*(1 << (b-l)) for l in range(b+1)) == (b+1)*(1 << b)
        if hit:
            p, w, t = hit
            assert accepted(scans, w) and len(p)+(t-1).bit_length() <= b
    hard = planted_rank_pair("1011")
    assert budget_hit(hard, 18) is None
    p, w, t = budget_hit(hard, 19)
    assert accepted(hard, w) and len(p)+(t-1).bit_length() == 19
    return min(costs), (len(serialized(hard)), len(w), 19)


def check_recovery():
    rng = Random(1774956)
    trials = queries = 0
    for h in range(1,6):
        for _ in range(70):
            core = []
            for side in range(2):
                order = list(range(h))
                rng.shuffle(order)
                core.append([(i, tuple(tuple(rng.randrange(3) for _ in range(3))
                                       for _ in range(2))) for i in order])
            feasible = []
            for w in strings(h):
                x = sum((b=="1") << i for i,b in enumerate(w))
                if all(runs(a,x) for a in core):
                    feasible.append(w+"00")
            def decide(scans):
                nonlocal queries
                queries += 1
                assert all(quarter_immunity(a) == 0 for a in scans)
                return any(all(runs(a,x) for a in scans) for x in range(1 << (h+2)))
            result = canonical_queries(*core, decide)
            assert result == (min(feasible) if feasible else None)
            trials += 1
    return trials, queries


def check_rank_family():
    words = entries = 0
    for k in range(1,6):
        seen = set()
        for s in strings(k):
            pair = planted_rank_pair(s)
            assert read_planted_word(pair) == s + "0"*(2*k+2)
            for x in strings(k):
                for y in strings(k):
                    assert accepted(pair, s+x+y+"00") == (x == y)
                    entries += 1
            if k <= 3:
                for w in strings(3*k+2):
                    answer = accepted(pair,w)
                    assert answer == (w[:k]==s and w[k:2*k]==w[2*k:3*k] and w[-2:]=="00")
                    if answer:
                        assert w not in seen
                        seen.add(w)
                    words += 1
    for s in ["1"*32, "0"*32, "10110001"*4]:
        pair = planted_rank_pair(s)
        assert len(serialized(pair)) == 3739 and len(pair[0]) == 98
        assert read_planted_word(pair) == s + "0"*66
    return words, entries


if __name__ == "__main__":
    check_tape()
    print("Budget checks, minimum for seed 1 and (input, output, minimum) for seed 1011:", check_budgets())
    print("Self-reductions and maximum-gap oracle queries:", check_recovery())
    print("Whole-cube comparisons and identity-matrix entries:", check_rank_family())
