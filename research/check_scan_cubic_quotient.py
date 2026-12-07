"""Finite checks of the cubic family, the planting moments, splicing and a Levin-budget miss."""
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random
from sys import argv

from audit_split_budget import candidate_tapes, matches
from scan_cubic_quotient import (CAP, UNIQUE, covers, kernel_dimension, padded, parity_covers,
                                 planted, planted_moments, scanners, word)
from scan_permutation_text import serialized
from scan_witness_budget import accepted, run_program

EXAMPLE = ((6,0,7),(5,3,4),(2,7,8),(6,1,4),(7,3,2),(1,5,6),(8,0,1),(8,2,5),(0,4,3))


def connected(rows):
    seen, todo = {0}, [0]
    while todo:
        v = todo.pop()
        for row in rows:
            if v in row:
                new = set(row)-seen
                seen.update(new)
                todo.extend(new)
    return len(seen) == len(rows)


def check_splices():
    assert list(covers(UNIQUE)) == [frozenset((1,2))]
    assert list(covers(CAP)) == [frozenset((0,2)),frozenset((2,3))]
    rng = Random(1780176)
    cores = [UNIQUE,CAP,EXAMPLE]
    for _ in range(36):
        ports = list(range(6))*3
        rng.shuffle(ports)
        cores.append(tuple(tuple(ports[i:i+3]) for i in range(0,18,3)))
    total = 0
    for core in cores:
        solutions = set(covers(core))
        assert set(parity_covers(core)) == solutions
        for size in (3,4,6):
            big = padded(core,size)
            if connected(core):
                assert connected(big)
            assert kernel_dimension(big) >= size
            out = [frozenset(v for v in a if v<len(core)) for a in parity_covers(big)]
            assert set(out) == solutions and len(out)==len(solutions)
            total += 1
    return total


def check_scans():
    rng = Random(256)
    tests = 0
    for _ in range(20):
        # Small enough to check every physical word, including both padding bits.
        rows, _ = planted(1,rng)
        pair = scanners(rows)
        target = {word(rows,a) for a in covers(rows)}
        for raw in range(1 << 11):
            bits = format(raw,"011b")
            assert accepted(pair,bits) == (bits in target)
            tests += 1
    return tests


def check_moments():
    # Fix the planted labels and true port locations by symmetry. Uniformly choose
    # the three of six remaining slots occupied by the first inactive variable.
    mass = alternatives = 0
    for positions in combinations(range(6),3):
        tail = [1 if i in positions else 2 for i in range(6)]
        rows = [(0,tail[2*i],tail[2*i+1]) for i in range(3)]
        mass += 1 << kernel_dimension(rows)
        alternatives += len(list(covers(rows)))-1
    assert planted_moments(1) == (Fraction(mass,20),Fraction(alternatives,20))
    # Individual pair-projection inequalities, using exact contingency-table counts.
    tested = 0
    for s in range(1,7):
        R = 3*s
        total = Fraction()
        for i in range(s+1):
            a = 3*i
            for j in range(2*s+1):
                for b in range(R+1):
                    c = 3*j-b
                    if not 0 <= c <= R or (a+b-c)%2:
                        continue
                    both = (a+b-c)//2
                    if not 0<=both<=min(a,b) or b-both>R-a:
                        continue
                    M = comb(R,a)*comb(a,both)*comb(R-a,b-both)
                    term = Fraction(comb(s,i)*comb(2*s,j)*M,comb(R,a)*comb(2*R,3*j))
                    assert 0 <= term <= 1
                    total += term
                    tested += 1
        assert total == planted_moments(s)[0]
    return tested


def finite_budget(replay):
    sol, = covers(EXAMPLE)
    assert sol == {3,6,8} and kernel_dimension(EXAMPLE) == 1
    w = word(EXAMPLE,sol)
    pair = scanners(EXAMPLE)
    text = serialized(pair)
    assert len(text)==997 and len(w)==29 and accepted(pair,w)
    B = 34
    assert len(w)+1+len(w).bit_length() == 35
    assert run_program("0"+w,text,len(w),32)==(w,30)
    for p in range(1,B-2-(len(text)+len(w)).bit_length()+1):
        assert any(b != w[i%p] for i,b in enumerate(w))
    assert "1" in w
    count = 0
    for length,code in candidate_tapes(B-len(w).bit_length()):
        time = 1 << (B-length)
        assert not matches(code,text,w,time)
        if replay:
            p = "11"+"".join(format(op,"04b")+("1"*d+"0" if op>=9 else "") for op,d in code)
            assert len(p) == length
            result = run_program(p,text,len(w),time)
            assert result is None or result[0]!=w
        count += 1
    assert count == 1227600
    return count


if __name__ == "__main__":
    print("Scanner word evaluations:", check_scans(), flush=True)
    print("Padded cores with independently checked projections:", check_splices(), flush=True)
    print("Exact planting type contributions:", check_moments(), flush=True)
    print("Tape descriptions excluded at budget 34:", finite_budget("--original-vm" in argv), flush=True)
