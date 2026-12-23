"""Bounds for odd n with 2^(u-1) <= n < 2^u and the desired number of level changes."""
from math import isqrt
def budget(u,changes):
    if u<72 or not 1<=changes<=6050001: raise ValueError("outside the proved range")
    R=changes
    d=isqrt(R-1)+1
    def cap(t):return (631*t+999)//1000
    F=sum((min(d,R-i)+1)*cap(u+min(R,i+d))+1 for i in range(0,R,d))
    return F,(2585*F+999)//1000+1
if __name__=="__main__":
    from argparse import ArgumentParser
    p=ArgumentParser()
    p.add_argument('--bits',type=int,default=72)
    p.add_argument('--changes',type=int,default=6050001)
    args=p.parse_args()
    print("Odd-to-odd steps, ordinary steps",budget(args.bits,args.changes))
