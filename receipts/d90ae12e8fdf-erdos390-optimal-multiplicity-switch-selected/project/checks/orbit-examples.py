"""Count the full switching class by exact integer coefficient extraction."""
from pathlib import Path
from functools import cache
from math import factorial, isqrt, comb, prod
import json
from collections import Counter
base=Path(__file__).parent
S=[2,3,5,7,11,13,17,19,23]
def prime(p):return p>=2 and all(p%q for q in range(2,isqrt(p)+1))
def count_orbit(n,M,selected):
    assert prod(selected)==factorial(n) and len(set(selected))==len(selected) and all(n<x<=M for x in selected)
    omit=set(range(n+1,M+1))-set(selected);rows=Counter();cols=Counter();old={}
    for p in range(max(isqrt(M),23)+1,n+1):
        if not prime(p):continue
        r=n//p
        if 1<=r<=13 and M//p==2*r+1:
            vals=[j//p for j in range((r+1)*p,M+1,p) if j in omit]
            assert len(vals)==1
            if vals[0] in S:rows[r]+=1;cols[vals[0]]+=1;old[p]=vals[0]
    # Fix column totals. A row is a set of distinguishable primes, producing
    # the indicated multinomial for each possible count vector in that row.
    available={r:[i for i,p in enumerate(S) if r<p<=2*r+1] for r in range(1,14)}
    @cache
    def fill(r,need):
        if r==14:return int(not any(need))
        allowed=available[r];vector=list(need)
        def assign(k,left):
            if k==len(allowed):
                if left or any(vector[i] and not any(i in available[rr] for rr in range(r+1,14)) for i in range(len(S))):return 0
                return fill(r+1,tuple(vector))
            i=allowed[k];v=vector[i];total=0
            for take in range(min(v,left)+1):
                vector[i]=v-take;total+=comb(left,take)*assign(k+1,left-take)
            vector[i]=v;return total
        return assign(0,rows[r])
    ans=fill(1,tuple(cols[p] for p in S));assert ans>=1
    return ans,[[p,u] for p,u in old.items()]
if __name__=='__main__':
    data=[json.loads(l) for l in (base/'endpoints-3-512.jsonl').read_text().splitlines()];out=[]
    for r in data:
        n=r['n'];m=r['f'];orbit,old=count_orbit(n,m,r['w']);out.append({'n':n,'m':m,'orbit':orbit,'marked':len(old)})
    r=json.loads((base/'2045-exact.json').read_text())[0];num,old=count_orbit(2045,4130,r['w']);out.append({'n':2045,'m':4130,'orbit':num,'marked':len(old)})
    print('Examples',[(r['n'],r['orbit'],r['marked']) for r in out if r['n'] in (200,239,400,447,500,512,2045)])
    print('Largest through 512',max(out[:-1],key=lambda r:r['orbit']))
    (base/'switch-orbits.json').write_text(json.dumps(out))
