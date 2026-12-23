from direct import *
import sys,random
def test(n,B):
    r=sum(B)%n
    A=forward(n,B)
    assert len(A)==len(B) and (r-triangle(len(A)))%(n//period(A,n))==0
    D=inverse(n,A,r)
    assert D==B,(n,B,r,A,D)
    return A,r

for n in range(1,int(sys.argv[1])+1):
    seen=set()
    for i in range(2**n):
        B=tuple(j for j in range(n) if i>>j&1)
        try:
            v=test(n,B)
            assert v not in seen
            seen.add(v)
        except:
            print(n,B,flush=True)
            raise
    print(n,len(seen),flush=True)

