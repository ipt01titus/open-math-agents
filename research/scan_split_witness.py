"""Maximum-gap scanner pairs forcing physically interleaved output from separated input."""
from math import comb
from scan_conditional_marginals import mask_pair
from scan_superlog_threshold import IDENTITY


def split_pair(x, y):
    if len(x) != len(y) or not x or any(b not in "01" for b in x+y):
        raise ValueError("two equally long nonempty bit strings required")
    k = len(x)
    rows = []

    def pin(i, bit):
        columns = tuple((0, 0, 2) if b == int(bit) else (2, 2, 2) for b in range(2))
        rows.append((i, columns))

    for j, bit in enumerate(x):
        pin(2*j, bit)
    for j in range(k):
        pin(2*k+j, "0")
    for j, bit in enumerate(y):
        pin(2*j+1, bit)
    return mask_pair(rows, [(i, IDENTITY) for i in range(3*k)], 1)


def witness(x, y):
    return "".join(a+b for a,b in zip(x,y)) + "0"*(len(x)+2)


def geometry(k):
    m = 3*k+2
    w = m.bit_length()
    row = w+12
    return 2*w+1+2*m*row, 2*w+1+k*row, k*row


def two_stream_extract(text):
    """Decode the known family layout from its literal serialization."""
    w = text.index("0")
    m = int(text[w+1:2*w+1], 2)
    k, rest = divmod(m-2, 3)
    n, gap, block = geometry(k)
    if rest or k <= 0 or len(text) != n:
        raise ValueError("invalid split-family length")
    row = w+12

    def read(start):
        return "".join(str(int(text[start+j*row+w:start+j*row+w+2] != "00"))
                       for j in range(k))

    return witness(read(gap-block), read(gap+block))


def remote_counts(lengths):
    remote = [0,0]
    pos = 0
    for side,length in enumerate(lengths):
        # Left can supply x (even), right can supply y (odd).
        remote[side%2] += (length + ((pos%2) != (side%2)))//2
        pos += length
    return tuple(remote)


def transcript_count_bound(k, q, code_length):
    """Numerator in a success fraction over all 2^(2k) seeds for one fixed cut and q."""
    remote = max(0, (2*k-q-1+3)//4)
    return comb(2*k+q, q) * (code_length+1)**q * 2**(2*k-remote)
