"""Independent original VM replay and finite checks of split input and transcript claims."""
from itertools import product
from math import comb
from scan_fixed_immunity_gap import quarter_immunity
from scan_permutation_text import runs, serialized
from scan_witness_budget import run_program
from scan_split_witness import (geometry, remote_counts, split_pair, transcript_count_bound,
                                two_stream_extract, witness)
from audit_split_budget import audit, candidate_tapes


def strings(k):
    return map("".join, product("01", repeat=k))


def layouts():
    cube = cuts = 0
    for k in (1,2,3):
        n, start, distance = geometry(k)
        base = "0"*k
        for x in strings(k):
            for y in strings(k):
                pair = split_pair(x,y)
                text = serialized(pair)
                w = witness(x,y)
                assert len(text) == n and two_stream_extract(text) == w
                assert all(quarter_immunity(side) == 0 for side in pair)
                index = sum(int(bit) << i for i,bit in enumerate(w))
                for z in range(1 << (3*k+2)):
                    assert all(runs(side,z) for side in pair) == (z == index)
                    cube += 1
                left = serialized(split_pair(x,base))
                right = serialized(split_pair(base,y))
                for cut in range(start,start+distance):
                    assert text[:cut] == left[:cut] and text[cut:] == right[cut:]
                    cuts += 1
    return cube,cuts


def compositions(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for first in range(total+1):
            for tail in compositions(total-first, parts-1):
                yield (first,)+tail


def phase_checks():
    cases = 0
    for k in range(1,8):
        for q in range(5):
            seen = 0
            for chunks in compositions(2*k,q+1):
                sides = [i%2 for i,n in enumerate(chunks) for _ in range(n)]
                expected = tuple(sum(i%2 != s and s == side for i,s in enumerate(sides))
                                 for side in (0,1))
                assert remote_counts(chunks) == expected
                assert 4*max(expected)+q+1 >= 2*k
                seen += 1
            assert seen == comb(2*k+q,q)
            cases += seen
    # Check the transcript union with integer arithmetic for concrete large k.
    for k in (1024,2048,4096,8192):
        for length in range(1,14):
            for q in range(k//(1024*(1<<length))+1):
                assert transcript_count_bound(k,q,length) <= 2**(2*k+1-k//3)
    return cases


def encode(code):
    return "11"+"".join(format(op,"04b") + ("1"*dest+"0" if op>=9 else "")
                        for op,dest in code)


def original_vm_replay():
    x, y = format(0xa1,"08b"), format(0x6c,"08b")
    pair = split_pair(x,y)
    text = serialized(pair)
    w = witness(x,y)
    count = 0
    for length, code in candidate_tapes(26):
        p = encode(code)
        assert len(p) == length
        result = run_program(p, text, len(w), 1 << (31-length))
        assert result is None or result[0] != w
        count += 1
    assert run_program("0"+w,text,len(w),32) == (w,27)
    assert audit(x,y,31) == (895,26,19,26,count)
    return count


if __name__ == "__main__":
    print("Whole-cube words and independent cut splits:", layouts())
    print("Phase-length records:", phase_checks())
    print("Original VM tape replays for the exact 32-bit budget:", original_vm_replay())
