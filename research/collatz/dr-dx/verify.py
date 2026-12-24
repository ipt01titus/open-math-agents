from search import solve
def forward(y):
    u=y; j=r=L=l=0
    while u!=1:
        v=3*u+1
        a=(v & -v).bit_length()-1
        u=v>>a
        j+=1
        l=l+1 if a==1 else 0
        L=max(L,l)
        r+=a==1
    t=j
    while 3**(t+r-L)*(y+1)**2>4**(t+1): t+=1
    return j,t-j
if __name__=='__main__':
    a=[]
    for y in range(3,250001,2):
        j,b=forward(y)
        if b<=60:a.append((y,j))
    assert a==solve(60)[3]
    print('OK',len(a), 'matches through 250000')
