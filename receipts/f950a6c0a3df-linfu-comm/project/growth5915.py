"""Verify all six transitions against independent inversion sequences."""
from probe5915 import Counter, product, inv

def grow6(prev):
    out=Counter()
    for (k,a,b,r,u,p),v in prev.items():
        out[k+1,a,b,r+1,1,p+int(p>1)]+=v
        for t in range(1,k+1):
            for j in range(1,t+1):
                out[t,a+(j==1),b+(t<k or j==k),r,u+1,p+int(p>1 or j==1)]+=v
    return out

if __name__=='__main__':
    A=Counter({(1,1,1,0,1,1):1})
    for n in range(1,11):
        B=Counter(s for e in product(*map(range,range(1,n+1))) if (s:=inv(e)))
        if A!=B: raise ValueError(n)
        print(n,A.total(),len(A))
        A=grow6(A)
