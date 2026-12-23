from cells import *
from functools import lru_cache
def count(A,B,X,Y,k):
    @lru_cache(None)
    def f(j,d):
        if A*3**d>=Y*2**j or 10**6*B*3**d<=999999*X*2**j:return 0
        if j==k:return 1
        return f(j+1,d)+f(j+1,d+1)
    return f(0,0)
def verify():
    worst=0
    for j in range(64,128):
        X=j;Y=19*(j+1)
        w=0
        for A in range(X,Y,16):
            B=min(A+16,Y)
            v=count(A,B,X,Y,69)
            assert v==words(A,B,X,Y,69)
            w+=v
        assert w*64*50<47*(2**60)*j
        if F(64*w,2**60*j)>worst:
            worst=F(64*w,2**60*j);pair=j,w
        print(j,w)
    print(pair,worst,float(worst))
if __name__=="__main__":verify()
