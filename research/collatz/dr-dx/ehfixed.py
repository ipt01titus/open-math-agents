"""Finite membership test for the fixed-d family. T halves after an odd input."""

def certificate(n):
    if n<=1:raise ValueError('n must exceed one')
    t=n-1
    d=1
    while t%3==0:
        t//=3
        d+=1
    Lmax=n.bit_length()-1
    Emax=(10*(Lmax+d)-27)//17
    def backward(y,i,E,w):
        if i==d:
            for L in range(1,Lmax+1):
                q,b=divmod(y+1,3**L)
                if b:break
                m=2**L*q-1
                if m>=n or not m%3:continue
                if 10*(L+d)<17*E+27:continue
                path='1'*L+w
                s=0
                x=m
                for bit in path:
                    assert int(bit)==x%2
                    s+=10 if x%2 else -17
                    if s<=0:break
                    x=(3*x+1)//2 if x%2 else x//2
                else:
                    assert x==3*n+2 and s>=27
                    return m,path,s
            return
        if not y%3:return
        for e in range(Emax-E+1):
            v,b=divmod(2**(e+1)*y-1,3)
            if b:continue
            val=backward(v,i+1,E+e,'1'+'0'*e+w)
            if val:return val
    return backward(3*n+2,0,0,'')

if __name__=='__main__':
    for n in (1135,4591,37423,109567,551935,1215487,23665663,14707711):
        print(n,certificate(n))
