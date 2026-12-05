"""Find cofactor classes giving a smaller common source after the initial climb.

For n=2^k*m-1, k>=3, write v=3^(k-3)*m. The three summit
values at shifts 0, 1, and 3 are 27v-1, 9v-1, and v-1.
All arithmetic is integral. Smaller dyadic cylinders are tested first.
"""
from argparse import ArgumentParser


def trace(n, steps):
    odds = 0
    for _ in range(steps):
        if n % 2:
            n = (3*n+1)//2
            odds += 1
        else:
            n //= 2
    return n, odds


def cylinders(depth):
    pending = [1]
    result = []
    for t in range(1, depth+1):
        next_pending = []
        for v in pending:
            upper, p = trace(27*v-1, t)
            for shift, scale in ((1, 9), (3, 1)):
                lower, q = trace(scale*v-1, t)
                if lower == upper and q == p+shift:
                    result.append((t, v, shift))
                    break
            else:
                next_pending.extend((v, v+(1 << t)))
        pending = next_pending
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=14)
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    if args.depth < 1:
        parser.error("Choose a positive depth.")
    rows = cylinders(args.depth)
    covered = sum(1 << (args.depth-t) for t, _, _ in rows)
    print(f"{len(rows)} disjoint cylinders, {covered}/{1 << (args.depth-1)} odd classes")
    if args.list:
        for t, v, shift in rows:
            print(t, v, shift)
