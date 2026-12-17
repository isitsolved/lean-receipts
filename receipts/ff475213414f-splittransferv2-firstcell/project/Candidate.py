"""Binary arithmetic and factor multiplicities."""
from functools import lru_cache
from collections import Counter
def div(x,y):
    assert y
    q=0
    while x.bit_length()>=y.bit_length():
        n=x.bit_length()-y.bit_length()
        x^=y<<n;q^=1<<n
    return q,x
def exact(x,y):
    q,r=div(x,y);assert not r
    return q
def gcd(a,b):
    while b:a,b=b,div(a,b)[1]
    return a
def mul(x,y):
    a=0
    while y:
        if y&1:a^=x
        x<<=1;y>>=1
    return a
def rad(x):
    if x==1:return 1
    g=gcd(x,(x&int('10'*37,2))>>1)
    if g==1:return x
    h=sum((g>>(2*i)&1)<<i for i in range(37))
    assert mul(h,h)==g
    q=exact(x,g)
    s=rad(h)
    return mul(s,exact(q,gcd(s,q)))
@lru_cache(None)
def distinct(x):
    out=[]
    i=0;r=2
    while x!=1:
        i+=1
        assert i<=73
        r=div(mul(r,r),x)[1]
        h=gcd(x,r^2)
        d=h.bit_length()-1
        assert d%i==0
        out.extend([i]*(d//i))
        x=exact(x,h)
    return tuple(out)
@lru_cache(1024)
def pattern(x):
    assert x.bit_length()==74
    # Retain exactly the multiplicities of irreducibles of each degree.
    prev=Counter()
    out=[]
    m=0
    while x>1:
        y=rad(x)
        now=Counter(distinct(y))
        if m:
            assert now<=prev
            out.extend((d,m) for d in (prev-now).elements())
        prev=now
        x=exact(x,y);m+=1
    out.extend((d,m) for d in prev.elements())
    assert sum(d*m for d,m in out)==73
    return tuple(sorted(out))
def bits(f):
    if len(f)!=74 or f[0]!=1 or not all(isinstance(t,int)for t in f):
        raise ValueError('expect 74 integral coefficients, leading coefficient one')
    return sum((c&1)<<i for i,c in enumerate(reversed(f)))
