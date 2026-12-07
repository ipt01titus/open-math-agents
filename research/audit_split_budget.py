"""Exhaust a finite Levin stage by parsing only bytecode that could print the target.

Primitive literal/period modes are tested exactly. Out-of-range jump targets can be
shortened to zero on any successful run: a taken out-of-range jump never halts.
"""
from itertools import product
from scan_split_witness import split_pair, witness
from scan_permutation_text import serialized


def candidate_tapes(max_length):
    for n in range(1,(max_length-2)//4+1):
        base = 2+4*n
        for ops in product(range(13), repeat=n):
            # The desired word is mixed and longer than n. A halting run needs
            # a loop, a conditional exit and a change of position or tape symbol.
            if 0 not in ops or not (8 in ops or (6 in ops and 7 in ops)):
                continue
            if not any(10 <= op <= 12 for op in ops) or not any(1 <= op <= 5 for op in ops):
                continue
            jumps = [j for j,op in enumerate(ops) if op >= 9]
            room = max_length-base-len(jumps)
            if room < 0:
                continue
            for dest in product(range(min(n,room+1)), repeat=len(jumps)):
                length = base+len(jumps)+sum(dest)
                if length > max_length or not any(t <= j for j,t in zip(jumps,dest)):
                    continue
                targets = dict(zip(jumps,dest))
                yield length, tuple((op,targets.get(j,0)) for j,op in enumerate(ops))


def matches(code, text, word, ticks):
    pc = pos = emitted = 0
    writes = {}
    for _ in range(ticks):
        if pc >= len(code):
            return False
        op,dest = code[pc]
        value = writes.get(pos, text[pos] if 0 <= pos < len(text) else "_")
        pc += 1
        if op == 0:
            return emitted == len(word)
        if op in (1,2):
            pos += -1 if op == 1 else 1
        elif op in (3,4,5):
            writes[pos] = "01_"[op-3]
        elif op in (6,7,8):
            bit = value if op == 8 else "01"[op-6]
            if emitted == len(word) or bit != word[emitted]:
                return False
            emitted += 1
        elif op == 9 or value == "01_"[op-10]:
            pc = dest
    return False


def audit(x, y, budget):
    word = witness(x,y)
    text = serialized(split_pair(x,y))
    time_bits = len(word).bit_length()  # ceil(log2(m+1))
    max_length = budget-time_bits
    assert len(word) > max_length//4 and "0" in word and "1" in word
    if 1+len(word)+time_bits <= budget:
        raise AssertionError("literal hit")
    period_bits = (len(text)+len(word)).bit_length()
    max_period = budget-2-period_bits
    if max_period >= 0:
        if set(word) <= {"0"}:
            raise AssertionError("empty-period hit")
        for p in range(1,max_period+1):
            if all(b == word[i%p] for i,b in enumerate(word)):
                raise AssertionError(("period hit",p))
    count = 0
    for length,code in candidate_tapes(max_length):
        count += 1
        if matches(code,text,word,1 << (budget-length)):
            raise AssertionError(("tape hit",length,code))
    return len(text), len(word), max_period, max_length, count


if __name__ == "__main__":
    x, y = format(0xA136,"016b"), format(0x6D24,"016b")
    print("Encoded bits, witness bits, maximum period, program length cap, tape candidates:")
    print(audit(x,y,33))
