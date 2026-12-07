"""Finite Levin budgets for explicit read-once scans. Guest programs have no host I/O.

Words are emitted in physical coordinate order (coordinate zero first).
The input to a guest is the public binary serialization of the pair.
"""
from scan_conditional_marginals import mask_pair
from scan_permutation_text import runs, serialized
from scan_superlog_threshold import IDENTITY, override


def literal_bits(length, x):
    return format(x, f"0{length}b") if length else ""


def parse_tape(bits):
    """Four-bit opcodes. Jumps 9..12 are followed by an absolute unary instruction index."""
    code = []
    i = 0
    while i < len(bits):
        if i + 4 > len(bits):
            return None
        op = int(bits[i:i+4], 2)
        i += 4
        if op > 12:
            return None
        target = 0
        if op >= 9:
            end = bits.find("0", i)
            if end < 0:
                return None
            target = end - i
            i = end + 1
        code.append((op, target))
    return code


def run_program(program, text, m, ticks):
    """Return (output, elapsed) only on a successful halt within the stated budget."""
    if program.startswith("0"):
        out = program[1:]
        return (out, len(out) + 1) if len(out) + 1 <= ticks else None
    if program.startswith("10"):
        pattern = program[2:] or "0"
        used = len(text) + m + 1
        if used <= ticks:
            return (pattern * ((m+len(pattern)-1)//len(pattern)))[:m], used
        return None
    if not program.startswith("11"):
        return None
    code = parse_tape(program[2:])
    if not code:
        return None
    written = {}
    pos = pc = 0
    out = []
    for tick in range(1,ticks+1):
        if not 0 <= pc < len(code):
            return None
        op, target = code[pc]
        symbol = written.get(pos, text[pos] if 0 <= pos < len(text) else "_")
        pc += 1
        if op == 0:
            return "".join(out), tick
        if op == 1:
            pos -= 1
        elif op == 2:
            pos += 1
        elif 3 <= op <= 5:
            written[pos] = "01_"[op-3]
        elif op in (6,7):
            out.append(str(op-6))
        elif op == 8:
            if symbol == "_":
                return None
            out.append(symbol)
        elif op == 9:
            pc = target
        elif symbol == "01_"[op-10]:
            pc = target
    return None


def accepted(scans, bits):
    if len(bits) != len(scans[0]) or any(b not in "01" for b in bits):
        return False
    word = sum((b == "1") << i for i,b in enumerate(bits))
    return all(runs(side,word) for side in scans)


def budget_hit(scans, budget):
    """Audit all binary descriptions at most budget bits; misses only concern this budget."""
    if budget < 0:
        raise ValueError("expected a nonnegative budget")
    text = serialized(scans)
    m = len(scans[0])
    for length in range(budget+1):
        ticks = 1 << (budget-length)
        # Every available output mode charges at least one tick per bit plus a halt.
        if ticks < m+1:
            continue
        for x in range(1 << length):
            program = literal_bits(length,x)
            result = run_program(program,text,m,ticks)
            if result is not None and accepted(scans,result[0]):
                return program, result[0], result[1]
    return None


def planted_rank_pair(secret):
    """Require z=secret and x=y, with final even one-bit pads on the joint language."""
    if not secret or any(b not in "01" for b in secret):
        raise ValueError("expected a nonempty binary string")
    k = len(secret)
    first = []
    for i,b in enumerate(secret):
        cols = tuple((0,0,2) if bit == int(b) else (2,2,2) for bit in (0,1))
        first.append((i,cols))
    for i in range(k):
        first.append((k+i, ((0,0,2),(1,1,2))))
        first.append((2*k+i, ((0,2,2),(2,0,2))))
    second = [(i,IDENTITY) for i in reversed(range(3*k))]
    return mask_pair(first,second,1)


def read_planted_word(scans):
    """A single candidate generator. Its output is always checked on the actual input."""
    m = len(scans[0])
    if m < 5 or (m-2)%3:
        return None
    k = (m-2)//3
    out = ["0"]*m
    for i, cols in scans[0][:k]:
        if not 0 <= i < k:
            return None
        if cols[0][0] == cols[1][0] or 0 not in (cols[0][0],cols[1][0]):
            return None
        out[i] = "0" if cols[0][0] == 0 else "1"
    bits = "".join(out)
    return bits if accepted(scans,bits) else None


def canonical_queries(first, second, decide):
    """On a YES core, use only exact maximum-gap queries, keeping their sizes equal."""
    h = len(first)
    if len(second) != h:
        raise ValueError("unequal core lengths")
    bits = []
    word = 0
    for i in range(h):
        pins = (1 << (i+1))-1
        test = mask_pair(override(first,pins,word),override(second,pins,word),1)
        answer = decide(test)
        bits.append("0" if answer else "1")
        if not answer:
            word |= 1 << i
    candidate = "".join(bits) + "00"
    return candidate if accepted(mask_pair(first,second,1),candidate) else None
