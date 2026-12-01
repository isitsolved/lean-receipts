"""Independent integer-only verification: can a subset of omitted factors multiply to the surplus?"""
import argparse,json,math,time
from pathlib import Path
from functools import cache

def primes(u):
    out=[]
    for p in range(2,u+1):
        if all(p%q for q in out if q*q<=p):out.append(p)
    return out

def lower_check(n,m,write=False):
    f=math.factorial(n)
    A=[v for v in range(n+1,m+1) if f%v==0]
    target,remainder=divmod(math.prod(A),f)
    if remainder:return True,{},0
    P=primes(m)
    A=[v for v in A if target%v==0]
    pivots={}
    @cache
    def possible(t):
        if t==1:return True
        best=None
        for p in reversed(P):
            if t%p:continue
            w=[v for v in A if v%p==0 and t%v==0]
            available=math.prod(w)
            b=t
            while b%p==0:b//=p
            pp=t//b
            if available%pp:
                pivots[t]=p
                return False
            if best is None or len(w)<len(best[1]):best=(p,w)
        assert best
        p,w=best
        pivots[t]=p
        def choose(i,rem):
            if rem%p:return possible(rem)
            while i<len(w):
                v=w[i];i+=1
                if rem%v==0 and choose(i,rem//v):return True
            return False
        return choose(0,t)
    no=not possible(target)
    return no,pivots if write else {},len(pivots)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('records');a.add_argument('output');args=a.parse_args()
    file=Path(args.records);out=Path(args.output)
    done={json.loads(l)['n'] for l in out.read_text().splitlines()} if out.exists() else set()
    for line in file.read_text().splitlines():
        case=json.loads(line);n=case['n'];m=case['f'];w=case['w']
        if n in done:continue
        assert w==sorted(set(w)) and w[0]>n and w[-1]==m and math.prod(w)==math.factorial(n)
        start=time.monotonic();no,table,nodes=lower_check(n,m-1,True);assert no,(n,m)
        with out.open('a') as f:print(json.dumps({'n':n,'f':m,'pivots':list(table.items())}),file=f)
        print(n,m,nodes,f'{time.monotonic()-start:.3f}s',flush=True)
