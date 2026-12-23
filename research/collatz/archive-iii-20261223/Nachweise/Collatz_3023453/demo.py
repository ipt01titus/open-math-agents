"""Print the explicit shortcut deadline for a start n or a dyadic class."""
from argparse import ArgumentParser
from exact import words
p=ArgumentParser()
g=p.add_mutually_exclusive_group(required=True)
g.add_argument('--n',type=int)
g.add_argument('--m',type=int,help='2^m <= n < 2^(m+1)')
p.add_argument('--coarse',action='store_true',help='Use closed bound for m >= 71')
args=p.parse_args()
m=args.m if args.n is None else args.n.bit_length()-1
if m<1 or (args.n is not None and args.n<2):p.error('n >= 2 or m >= 1 required')
k=m+3
if m<10: print(12)
elif args.coarse and m>=71:
    print(f'{k} + {k+1} * 2^{9+1726*k//24727}')
else:
    t=words(m)+k
    print(t if t.bit_length()<13000 else hex(t))
