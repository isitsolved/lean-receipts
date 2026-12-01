"""Count factorizations at the certified least endpoint by a canonical prime pivot."""
from collections import Counter
from functools import cache
from math import factorial,prod,isqrt
from pathlib import Path
import json,sys,time
from lower390 import primes
base=Path(__file__).parent

def count(n,m):
    F=factorial(n);V=[a for a in range(n+1,m+1) if F%a==0];t,r=divmod(prod(V),F);assert not r
    A=[v for v in V if t%v==0];P=[p for p in primes(m) if t%p==0];groups={p:[v for v in A if v%p==0] for p in P}
    # Record attainable p-exponents for each eligible factor once.
    val={}
    for p,ls in groups.items():
        for v in ls:
            y=v;e=0
            while y%p==0:y//=p;e+=1
            val[p,v]=e
    @cache
    def num(x):
        if x==1:return 1
        best=None
        for p in reversed(P):
            if x%p:continue
            free=x;e=0
            while free%p==0:free//=p;e+=1
            vs=[v for v in groups[p] if x%v==0]
            if sum(val[p,v] for v in vs)<e:return 0
            if best is None or len(vs)<len(best[1]):best=p,vs,e
        p,vs,needed=best
        def visit(i,rem,left):
            if not left:return num(rem)
            result=0
            while i<len(vs):
                v=vs[i];i+=1;k=val[p,v]
                if k<=left and rem%v==0:result+=visit(i,rem//v,left-k)
            return result
        return visit(0,x,needed)
    return num(t),num.cache_info().currsize

if __name__=='__main__':
    records=[json.loads(line) for line in (base/'endpoints-3-512.jsonl').read_text().splitlines()]
    lo=int(sys.argv[1]) if len(sys.argv)>1 else 3;hi=int(sys.argv[2]) if len(sys.argv)>2 else 512
    where=base/f'optimum-counts-{lo}-{hi}.jsonl';done={json.loads(s)['n'] for s in where.read_text().splitlines()} if where.exists() else set()
    for row in records:
        n=row['n'];m=row['f']
        if not lo<=n<=hi or n in done:continue
        start=time.monotonic();z,nodes=count(n,m);assert z>0
        with where.open('a') as f:print(json.dumps(dict(n=n,m=m,count=z,nodes=nodes)),file=f)
        if n%10==0 or time.monotonic()-start>2:print(n,m,z,nodes,round(time.monotonic()-start,2),flush=True)
