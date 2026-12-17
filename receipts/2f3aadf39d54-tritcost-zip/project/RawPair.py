"""Recover a separate, shorter point primitive and its full incidence sum."""
from Recover import coefs,poly,recover,transformed,scale,lift,evaluate
from Height import read,capacities
from itertools import product
from math import prod
from pathlib import Path
import json
if not __debug__:raise SystemExit('enable assertions')
def valuations(component):
    e,f,D=component
    assert D%f==0
    d=D//f
    V=[0]
    for j in range(1,e+1):
        loss=(j&-j).bit_length()-1
        V.append(max(1,min(V[j-i]+(d+i)//e for i in range(1,j+1))-loss))
    return V
def combine(row):
    v=[0]
    for p in row:
        T=valuations(p)
        for i in range(p[1]):
            v=[min(v[k]+T[j-k] for k in range(max(0,j-len(T)+1),min(len(v),j+1)))
                for j in range(len(v)+len(T)-1)]
    assert len(v)==74
    return v
def uniform():
    rows=[u for u in read() if u['a']]
    V=list(map(min,zip(*(combine(u['point']) for u in rows))))
    for u in rows:
        a=u['a']+2*(len(capacities(u['point']))-1)
        assert a<=232 and 9541**72*73*2**a*157**32<(1000*895)**72
    A=coefs(895,[32,32,8,1])
    B=coefs(7160,[64,4,4,1])
    for u in rows:
        for H,E,tab in [(895,u['point'],A),(7160,u['line'],B)]:
            assert all(t[1]>=b[1] for t,b in zip(coefs(H,capacities(E)),tab))
    assert max(z[2] for z in A)==85 and max(z[2] for z in B)==152
    assert all(v>=t[1] for v,t in zip(V[2:],A[2:]))
    return [(t[0],v)for v,t in zip(V,A)],B
def choices(residue,B,d,k):
    n=3**k
    M=n<<d
    u=((residue*pow(1<<d,-1,n))%n)<<d
    return range(u-((B+u)//M)*M,B+1,M)
def candidates(a,k=84):
    if k not in (84,85):raise ValueError('precision')
    A,B=uniform()
    n=3**k
    a=[t%n for t in a]
    if len(a)!=73 or sum(a)%n or not any(z%3 for z in a):raise ValueError('input')
    c=poly(a,k)
    opts=[choices(c[j],*A[j],k)for j in range(2,74)]
    assert prod(map(len,opts))<=(48 if k==84 else 1)
    count=0
    for v in product(*opts):
        f=[1,0,*v]
        if sum(x*x for x in f)*73**73>968**73:continue
        count+=1
        assert count<=(24 if k==84 else 1)
        yield f,a,B
def pairs(a,k=84):
    for f,x,B in candidates(a,k):
        r=lift(f,x,k,152)
        y=scale(transformed(r,3**152),2,3**152)
        z=poly(y,152)
        try:
            g=[1,0]+[recover(t,b)for t,b in zip(z[2:],B[2:])]
        except ValueError:continue
        if z[1] or g[2]!=8*f[2]:continue
        if sum(v*v for v in g)*73**73>7233**73:continue
        yield f,g
def test():
    A,B=uniform()
    options={j:1+2*b//((1<<v)*3**84) for j,(b,v) in enumerate(A) if j>=2 and 2*b>=((1<<v)*3**84)}
    assert options=={64:3,65:2,66:2,68:2,70:2}
    assert 968**73<73**73*(8*3**84)**2
    for k in [84,85]:
        for b,v in A[2:]:
            h=1<<v
            for z in [0,b//h,-(b//h)]:
                t=z*h
                l=choices(t%3**k,b,v,k)
                assert t in l and len(l)<=1+2*b//(h*3**k)
                assert all(-b<=x<=b and x%h==0 and (x-t)%3**k==0 for x in l)
                assert l.start-l.step < -b and l.stop>b
    # Plant a trace-zero test polynomial with two possible coefficients at j=64.
    # Only the point stage is expected to succeed. No global plane is imposed.
    x=[1,2]+[0]*71
    c=poly(x,1)
    f=[1,0]+[(1<<v)*(z*pow(1<<v,-1,3)%3) for z,(_,v) in zip(c[2:],A[2:])]
    alt=f[:]
    f[64]-=4*3**84
    k=1
    while k<85:
        j=min(85,2*k)
        x=lift(f,x,k,j)
        k=j
    assert not any(evaluate(f,x,3**85))
    L=[p for p,_,_ in candidates(x,84)]
    assert f in L and alt in L
    assert [p for p,_,_ in candidates(x,85)]==[f]
    assert not list(pairs(x,85))
    print('synthetic control at 84 digits',len(L),'point candidates, at 85 exactly one, rejected by line test')
    print('bound, both profiles, trace refinements and centered endpoints passed',options)
if __name__=='__main__':test()
