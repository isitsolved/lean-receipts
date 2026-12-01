"""Independent exact optimum counts using prime-power subset polynomials with multiplicities."""
from pathlib import Path
from math import prod,factorial,isqrt
from collections import Counter
from functools import cache
import json
w=Path(__file__).parent

def independent(n,m):
    F=factorial(n);V=tuple(v for v in range(n+1,m+1) if F%v==0)
    t,rem=divmod(prod(V),F);assert rem==0
    candidates={}
    for v in V:
        if t%v:continue
        x=v
        for p in range(2,isqrt(v)+1):
            if x%p==0:
                candidates.setdefault(p,[]).append(v)
                while x%p==0:x//=p
        if x>1:candidates.setdefault(x,[]).append(v)
    # A target prime with zero candidates is itself a zero node.
    prime_divs=[];x=t
    for p in range(2,m+1):
        if x%p==0:
            prime_divs.append(p)
            while x%p==0:x//=p
    assert x==1
    groups=[(p,tuple(candidates.get(p,()))) for p in prime_divs];groups.sort(key=lambda pair:(len(pair[1]),pair[0]))
    @cache
    def ways(t):
        if t==1:return 1
        best=None
        for p,values in groups:
            if t%p:continue
            free=t
            while free%p==0:free//=p
            power=t//free;eligible=tuple(z for z in values if t%z==0)
            if prod(eligible)%power:return 0
            score=(len(eligible),p)
            if best is None or score<best[0]:best=(score,power,eligible)
        _,power,eligible=best
        polys={1:1}
        for z in eligible:
            added=[(k*z,v) for k,v in polys.items() if not t%(k*z)]
            for k,v in added:polys[k]=polys.get(k,0)+v
        return sum(mult*ways(t//k) for k,mult in polys.items() if not k%power)
    return ways(t)

if __name__=='__main__':
 import sys,time
 lo=int(sys.argv[1]) if len(sys.argv)>1 else 3;hi=int(sys.argv[2]) if len(sys.argv)>2 else 512
 rows=[json.loads(l) for l in (w/'endpoints-3-512.jsonl').read_text().splitlines()]
 out=w/f'counts-crosscheck-{lo}-{hi}.jsonl';done={json.loads(l)['n'] for l in out.read_text().splitlines()} if out.exists() else set()
 for r in rows:
    n=r['n'];m=r['f']
    if n in done or not lo<=n<=hi:continue
    z=independent(n,m)
    with out.open('a') as f:print(json.dumps(dict(n=n,m=m,count=z)),file=f)
    if n%25==0:print(n,z,flush=True)
