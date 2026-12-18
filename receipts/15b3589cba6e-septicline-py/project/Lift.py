"""Lift isolated square octics and test reconstructed vectors over Q."""
import json,itertools,sys
from fractions import Fraction
from math import gcd,lcm,comb,isqrt
from Orbit import Ring
data=json.load(open('octic.json'))
def octic(x,m=None):
    v=[0]*9
    for ex,row in data:
        z=1
        for a,b in zip(x,ex):z*=a**b
        if z:
            if m:z%=m
            for i,c in enumerate(row):v[i]+=z*c
    return [t%m for t in v] if m else v

def chart(v,t):
    if t is None:return v
    return [sum(v[j]*comb(j,i)*t**(j-i) for j in range(i,9)) for i in reversed(range(9))]
def test(v):
    f=Ring().trim(v)
    return bool(f and Ring().monicRoot(f))
def residual(v,m,t):
    f=chart(v,t)
    n=pow(f[8],-1,m)
    f=[z*n%m for z in f]
    g=[0]*4+[1]
    d=(1+m)//2
    for i in range(3,-1,-1):g[i]=(f[i+4]-sum(g[j]*g[i+4-j] for j in range(i+1,4)))*d%m
    return [(f[i]-sum(g[j]*g[i-j] for j in range(i+1)))%m for i in range(4)]
def solve(A,y,p):
    a=[[*r,s] for r,s in zip(A,y)]
    for i in range(4):
        k=next((k for k in range(i,4) if a[k][i]%p),None)
        if k is None:return
        a[k],a[i]=a[i],a[k]
        inv=pow(a[i][i],-1,p)
        a[i]=[t*inv%p for t in a[i]]
        for k in range(4):
            if k!=i:a[k]=[(s-a[k][i]*t)%p for s,t in zip(a[k],a[i])]
    return [r[4] for r in a]
def rat(a,m):
    r,s=m,a
    e,f=0,1
    while 2*s*s>m:
        k=r//s
        r,s=s,r-k*s
        e,f=f,e-k*f
    if 2*f*f<=m and gcd(f,m)==1:return Fraction(s,f)
def lift(x,p,t):
    i=x.index(1)
    cols=[j for j in range(5) if j!=i]
    def F(x,m):return residual(octic(x,m),m,t)
    y=F(x,p*p)
    A=[]
    for j in cols:
        z=list(x)
        z[j]+=p
        A.append([((b-a)//p)%p for a,b in zip(y,F(z,p*p))])
    A=list(zip(*A))
    m=p
    for h in range(1,21):
        r=F(x,m*p)
        assert all(t%m==0 for t in r)
        u=solve(A,[-(t//m) for t in r],p)
        if u is None:return 'singular'
        x=list(x)
        for j,v in zip(cols,u):x[j]+=m*v
        m*=p
        if h in (1,2,3,5,8,12,16,20):
            q=[rat(a,m) for a in x]
            if None not in q:
                d=lcm(*(a.denominator for a in q))
                z=[int(a*d)for a in q]
                f=octic(z)
                if test(f):
                    print('RATIONAL',z,f,flush=True)
                    return 'rational'
    return 'unresolved'
def generate(p):
    import numpy as np
    coeff=np.array([v for _,v in data],dtype=np.int64)%p
    for pos in reversed(range(5)):
        for n in range(0,p**(4-pos),4000):
            r=np.arange(n,min(p**(4-pos),n+4000))
            x=np.zeros((len(r),5),dtype=np.int64)
            x[:,pos]=1
            for i in range(4,pos,-1):x[:,i]=r%p;r=r//p
            t=np.ones((len(r),len(data)),dtype=np.int64)
            for i in range(5):
                b=np.array([u[i] for u,_ in data])
                t*=x[:,i,None]**b[None,:]
            v=(t%p)@coeff%p
            for a,f in zip(x.tolist(),v.tolist()):
                if not any(f):yield a,None,'zero';continue
                q=None if f[-1] else next((j for j in range(p)if chart(f,j)[8]%p),None)
                if q is None and not f[-1]:yield a,None,'exceptional';continue
                if not any(residual(f,p,q)):yield a,q,'square'
def main(p):
    from collections import Counter
    tally=Counter()
    for x,t,k in generate(p):
        s=lift(x,p,t)if k=='square' else k
        tally[s]+=1
        if s=='singular' and tally[s]<=10:print('singular',x)
    print(p,tally)
if __name__=='__main__':main(int(sys.argv[1]))
