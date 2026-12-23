from bounds import bound
def independent(x,N,r,d):
    # use strict upper bit bounds, integer sums and telescoping endpoint enumeration
    def safe(bits):
        return -(-631*bits//1000)
    cutoff=2*safe(d+2+((2*N)**15+N).bit_length())+2
    b=r
    j=0
    while j<=r:
        T=min(j+d,r+1)
        L=max(cutoff,safe((x+N).bit_length()+T))
        b+=(T-j+1)*L+1-(T-j)
        j=T
    return b
for N,r,d,z in [(10**6,1552,40,999563),(10**8,17569,133,99999405),(10**10,177529,422,9999948597),(10**12,1778917,1334,999999364361)]:
    assert independent(2**72,N,r,d)==bound(2**72,N,r,d)==z<N
    print(N,r+1,z)
