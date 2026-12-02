"""Independent exact trace proof with a sparse cover by integer intervals."""
from pathlib import Path
from functools import cache
from math import gcd,isqrt,prod
from fractions import Fraction as F

@cache
def factor(n):
    out=[];k=2
    while k*k<=n:
        if n%k==0:
            a=0
            while n%k==0:n//=k;a+=1
            out.append((k,a))
        k+=1
    if n>1:out.append((n,1))
    return out
@cache
def divisors(n):
    a=[1]
    for p,k in factor(n):a=[d*p**j for d in a for j in range(k+1)]
    return a
@cache
def squarefree(n):
    a=[(1,1)]
    for p,_ in factor(n):a += [(d*p,-v) for d,v in a]
    return a
@cache
def phi(n):return prod((p-1)*p**(k-1) for p,k in factor(n))

def trace(m,n):
    ans=0;counts=0
    for d in divisors(m):
        sf=squarefree(d);bound=n//(m//d)
        num=(d==1)+sum(sign*(bound//s) for s,sign in sf)
        counts+=num
        if num:
            total=sum(sign*(d//s)*(1+n//(d//s)) for s,sign in sf)
            ans+=num*(phi(m)//phi(d))*total
    assert counts==n+1
    return ans

def certify(m,low,high):
    # Normalized trace at adjacent n changes by at most R+2 when n<m.
    R=prod(F(p+1,p-1) for p,_ in factor(m));C=(R+2)*phi(m)
    checks=[];n=low
    while n<=high:
        v=trace(m,n);assert v>0,(m,n,v)
        horizon=(v*C.denominator-1)//C.numerator
        checks.append((n,v,min(n+horizon,high)));n+=horizon+1
    return checks

if __name__=='__main__':
    w=Path(__file__).parent
    records=[tuple(map(int,l.split())) for l in (w/'trace-residuals.tsv').read_text().splitlines()]
    total=0
    with (w/'trace-sampled-cover.tsv').open('w') as f:
        for m,a,b in records:
            for i,v,e in certify(m,a,b):print(m,i,v,e,file=f);total+=1
    print('Independent grouped trace and modulus-specific difference bound certify',len(records),'moduli in',total,'intervals.')
