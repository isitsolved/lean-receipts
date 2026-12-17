"""Exact possible reductions modulo 2 of monic integral primitive polynomials."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import json
if not __debug__:raise SystemExit('enable assertions')
N={1:2,2:1,7:18,14:1161}
@lru_cache(None)
def profiles(ef):
    out={():0}
    for e,f in ef:
        nxt={}
        for state,charge in out.items():
            for d,n in N.items():
                if f%d:continue
                h=f//d
                slots=[i for i,(l,k,c) in enumerate(state)if l==d]
                if len(slots)<n:slots.append(len(state))
                for i in slots:
                    s=list(state)
                    if i==len(s):s.append((d,0,0))
                    _,k,c=s[i]
                    s[i]=(d,k+e*h,c+h)
                    z=tuple(sorted(s))
                    # Pairwise first-level collisions, largest e processed first.
                    v=charge+e*d*(c*h+h*(h-1)//2)
                    if z not in nxt or nxt[z]>v:nxt[z]=v
        out=nxt
    ans={}
    for state,charge in out.items():
        key=tuple((d,k)for d,k,c in state)
        assert sum(d*k for d,k in key)==73
        if key not in ans or ans[key]>charge:ans[key]=charge
    return ans
def count(key):
    rem=dict(N)
    num=1
    for (d,k),n in sorted(Counter(key).items()):
        num*=comb(rem[d],n)
        rem[d]-=n
    return num
def patterns(row,side):
    return profiles(tuple(sorted(((e,f)for e,f,z in row[side]),reverse=True)))
def generate():
    data=json.loads(Path('pairs.json').read_bytes())['at2']
    total=[]
    for threshold in (1,152):
        masks={}
        for side in ('point','line'):
            M={}
            for i,row in enumerate(data):
                if row['a']<threshold:continue
                for key,v in patterns(row,side).items():
                    M.setdefault(key,[]).append([i,v])
            masks[side]=set(M)
            total.append([threshold,side,[[key,M[key]] for key in sorted(M)]])
            vals=len(M),sum(map(count,M)),sum(count(k)for k,vs in M.items() if min(v for i,v in vs)==0)
            assert vals=={(1,'point'):(930,252166406,20918),(1,'line'):(935,252166434,20936),
                          (152,'point'):(37,480,20),(152,'line'):(45,600,38)}[threshold,side]
            for i,r in enumerate(data):
                if r['a']>=threshold:assert (min(patterns(r,side).values())==0)==(r['m']==2 and r['t']==1)
            print(threshold,side,*vals)
        U=set.union(*masks.values())
        assert (len(U),sum(map(count,U)))==((969,252166926) if threshold==1 else (74,1064))
        print(threshold,'union',len(U),sum(map(count,U)))
    Path('masks.json').write_bytes((json.dumps(total,separators=(',',':'))+'\n').encode())
if __name__=='__main__':generate()
