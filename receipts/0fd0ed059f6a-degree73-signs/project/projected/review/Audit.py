"""Independent replay of fixed schedules, conditional on the angular log and prime data."""
from pathlib import Path
from math import comb,isqrt,prod
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
if not __debug__:raise SystemExit('enable assertions')
P=Path(__file__).resolve().parents[1]
load=lambda p: json.loads((P/p).read_text('utf8'))
types=load('types.json')
sched=load('schedule.json')
rows=load('../pairs.json')['at2']
angles={int(a):F(int(b),256000000) for a,b,*_ in
        (line.split() for line in (P/'angle.log').read_text('utf8').splitlines())}

@lru_cache(None)
def exact(q,d):
    v=q**d-sum(exact(q,e)for e in range(1,d)if d%e==0)
    assert v%d==0
    return v
def pop(q,d):
    return sum(exact(q,e)//e for e in range(1,d+1) if d%e==0)

def group(q,d,m,l=None):
    n=pop(q,d)
    if l is None:return [(d*j,F(comb(n+j-1,j))) for j in range(m+1)]
    if l>n:return []
    a=[(d*j,F(comb(n,j),comb(l,j))) for j in range(l+1)]
    return a+[(d*m,F(comb(n,l)*comb(m-1,l-1)))]

def merge(q,t,groups):
    best={0:F(1)}
    for g in groups:
        out={}
        for d,r in g:
            for a,x in best.items():
                z=x*r
                if a+d not in out or z<out[a+d]:out[a+d]=z
        best=out
    v=min((r*q**max(0,t-a) for a,r in best.items()),default=F(0))
    return v.numerator//v.denominator

@lru_cache(None)
def tail(q,k):
    total=simple=0
    for shape in types[str(q)]:
        dims=[(int(d),m)for d,m in shape.items()]
        assert sum(d*m for d,m in dims)==73
        simple+=merge(q,73-k,[group(q,d,m)for d,m in dims])
        for ls in product(*(range(1,m+1) for d,m in dims)):
            total+=merge(q,73-k,[group(q,d,m,l) for (d,m),l in zip(dims,ls)])
    return min(simple,total,q**(73-k))

def ceil_B(a):
    y=9493**72*2**a*157**32
    # Bitwise floor rather than an interval search.
    b=0
    for bit in reversed(range(25)):
        t=b+(1<<bit)
        if 73*t**72<y:b=t
    assert 73*b**72<y<=73*(b+1)**72
    return F(b+1,1000)
def L(B,M,j):
    w=4*angles[min(j,73-j)]**2*B**j*73**(73-j)/(j**j*(73-j)**(73-j))
    if j==2:w=min(w,B*B)
    # First find the smallest integer bounding the unrestricted open width.
    n=isqrt((w.numerator-1)//w.denominator)+1
    assert (n-1)**2<w<=n*n
    return (n+M-1)//M
def trits(n):
    k=0
    while n>1:n=(n+2)//3;k+=1
    return k

def main():
    tame=0
    for mult in (((1,2),(7,1),(1,4),(7,4)),((1,2),(7,1),(2,2),(14,2))):
        a=prod(comb(pop(157,d)+m-1,m)for d,m in mult)
        assert a%157==0
        tame+=a//157
    print('157 fixed-trace count',tame)
    assert all(r['a']<=156 or r['a'] in (190,222,226) for r in rows)
    N=0
    for a,h,c in [(156,0,1),(190,3,16),(222,4,32),(226,4,96)]:
        if h:
            forms=[r['point'] for r in rows if r['a']==a]
            assert len(forms)==2
            for form in forms:
                assert sum(d for e,f,d in form)==a
                assert all(d%f==0 and d<=h*e*f for e,f,d in form)
                assert sum(e*f for e,f,d in form)==73
        M=157*2**(2*h)
        count=37*tame*2**(144*h-(a if h else 0))
        B=ceil_B(a)
        k0=1
        for q,k in sched.get(str(a),[]):
            assert k0<=k<=72 and all(q%p for p in range(2,isqrt(q)+1)) and M%q
            for j in range(k0+1,k+1):count*=L(B,M,j)
            count*=tail(q,k)
            M*=q
            k0=k
        for j in range(k0+1,74):count*=L(B,M,j)
        N+=count*c
        print(a,B,trits(count),trits(count*c))
    print('total',trits(N),float(F(N,3**3380)))
    assert N<3**3380
    print('precisions',[trits(max(L(ceil_B(226)*c,m,j) for j in range(2,74)))
                         for c,m in [(1,1),(1,157),(1,256),(1,40192),(8,1)]])
if __name__=='__main__':main()
