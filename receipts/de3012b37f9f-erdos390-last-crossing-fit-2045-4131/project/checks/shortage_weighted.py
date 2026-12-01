"""Weighted necessary conditions for the omitted prime-factor budgets."""
from functools import cache
from pathlib import Path
from math import isqrt,prod
import json
from itertools import product
from lower390 import primes
P=primes(5000)
small=(2,3,5,7,11,13,17,19,23)

def vp(x,p):
    c=0
    while x%p==0:x//=p;c+=1
    return c
def factorial_v(n,p):
    c=0
    while n:n//=p;c+=n
    return c
weights=[(1,)*k+(0,)*(len(small)-k) for k in range(1,len(small)+1)]
weights+= [tuple(h)+(0,)*(len(small)-len(h)) for h in product(range(3),repeat=4) if max(h)==2]
weights+= [tuple(h)+(0,)*(len(small)-len(h)) for h in product(range(2),repeat=5) if max(h)==1]
weights=list(dict.fromkeys(weights))
costs=[[sum(w*vp(j,p) for w,p in zip(ws,small)) for j in range(1,75)] for ws in weights]
@cache
def cheapest(w,lo,hi,count):
    return sum(sorted(costs[w][lo:hi])[:count])

def fails(n,c):
    m=2*n+c
    budgets=[factorial_v(m,p)-2*factorial_v(n,p) for p in small]
    groups={}
    for p in P:
        if p>m:break
        if p<=max(isqrt(m),small[-1]):continue
        lo=n//p;hi=m//p;r=hi-2*lo
        if r:
            key=(lo,hi,r);groups[key]=groups.get(key,0)+1
    for idx,ws in enumerate(weights):
        need=sum(mult*cheapest(idx,*k) for k,mult in groups.items())
        if need>sum(w*b for w,b in zip(ws,budgets)):return idx
    return None

if __name__=='__main__':
    initial=[tuple(map(int,l.split())) for l in Path('shortage-survivors.tsv').read_text().splitlines()]
    passed=[];elim=[]
    for c,n in initial:
        k=fails(n,c)
        if k is None:passed.append((c,n))
        else:elim.append((c,n,k))
    Path('weighted-survivors.tsv').write_text(''.join(f'{c} {n}\n' for c,n in passed))
    Path('weighted-rejections.tsv').write_text(''.join(f'{c} {n} {k}\n' for c,n,k in elim))
    for c in range(17):
        ns=[n for k,n in passed if k==c]
        print(c,len(ns),max(ns,default=0),flush=True)
