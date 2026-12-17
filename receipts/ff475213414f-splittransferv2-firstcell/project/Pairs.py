"""Joint local profiles of the point and line fields of level 157.
We generate in the orientation with a repeated initial character.
The point field of the original rational system is the dual in this convention.
"""
from itertools import product,combinations
from functools import lru_cache
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import json
if not __debug__:raise SystemExit('enable assertions')
g=[1,2,4,3,6,7,5]
def mul(x,y):return g[(g.index(x)+g.index(y))%7] if x*y else 0
def norm(a,b,c):
    t=g[-g.index(a or b or c)]
    return mul(a,t),mul(b,t),mul(c,t)
pts=sorted({norm(a,b,c)for a,b,c in product(range(8),repeat=3) if a or b or c})
assert len(pts)==73
@lru_cache(None)
def act(m,dual):
    # matrix (1 x z; 0 1 y; 0 0 t). Transposes generate the dual group.
    x,y,z,t=m
    def f(a,b,c):
        if dual:return norm(a,b^mul(a,x),mul(t,c)^mul(b,y)^mul(a,z))
        return norm(a^mul(x,b)^mul(z,c),b^mul(y,c),mul(t,c))
    out=[pts.index(f(*pt))for pt in pts]
    assert len(set(out))==73
    return out
def parts(X,gens):
    U=set(X);out=[]
    while U:
        p=min(U);U.remove(p);B=[p]
        for x in B:
            for r in gens:
                if r[x]in U:B.append(r[x]);U.remove(r[x])
                else:assert r[x]in B
        out.append(B)
    return out
def profile(F,layers,dual):
    L=[(length,[act(m,dual)for m in ms])for length,ms in layers]
    out=[]
    for B in parts(range(73),[act(F,dual)]+L[0][1]):
        sizes=[]
        for length,G in L:
            P=parts(B,G)
            assert len({len(c)for c in P})==1
            sizes.append(len(P))
        f=sizes[0];e=len(B)//f
        d=sum(length*(len(B)-k)for k,(length,G)in zip(sizes,L))
        assert d%f==0
        out.append((e,f,int(d)))
    return sorted(out)
def choices(m,h,t):
    seen=set()
    for basis in combinations(range(1,8),m):
        S={0}
        for b in basis:S|={v^b for v in S}
        if frozenset(S) in seen:continue
        seen.add(frozenset(S))
        for j in sorted(S-{0}) if h else [0]:
            for u in sorted(set(range(8))-S) if t else [0]:
                yield [(v,0,0,1) for v in basis],([(j,0,0,1)] if j else []),u
def data():
    R=[]
    for m,h in [(0,0),(1,0),(1,1),(2,1)]:
        Z=[(0,0,u,1)for u in (1,2,4)]
        Y=[(0,u,0,1)for u in (1,2,4)]
        for t,r in product(range(2),range(3)):
            if r==2 and m+t==0:continue
            same=None
            for X,J,u in choices(m,h,t):
                F=(u,0,0,2)
                inertia=X+([[],Z,Y+Z][r])
                L=[(2,inertia)]
                if h or (r==2 and m):
                    L.append((1,J+(Z if r==2 else [])))
                if h and r==2:L.append((Q(1,2),Z))
                p,q=[profile(F,L,d)for d in (True,False)]
                if same is None:same=p,q
                assert same==(p,q)
            assert same is not None
            a=sum(d for e,f,d in p)
            assert a==sum(d for e,f,d in q)
            if a:assert p.count((1,1,0))==(1 if r==2 else 2)
            R.append(dict(m=m,h=h,t=t,r=r,a=a,point=p,line=q))
    return R
def tame():
    R=[]
    for u in range(8):
        L=[(1,[(1,0,0,1)])]
        p,q=[profile((u,0,0,2),L,d)for d in (True,False)]
        assert p==q and sum(d for e,f,d in p)==32
        if u in (0,2):R.append(dict(f=14 if u else 7,point=p,line=q))
        else:assert p==R[-1]['point']
    return R
if __name__=='__main__':
    A=data();B=tame()
    for cut,n,k in [(0,23,38),(1,21,36),(152,10,20)]:
        rows=[r for r in A if r['a']>=cut]
        assert len(rows)==n
        P,L=[{tuple(r[key])for r in rows}for key in ('point','line')]
        assert len(P)==len(L)==n and len(P|L)==k
    print('dyadic pairs',len(A),len({(tuple(r['point']),tuple(r['line']))for r in A}))
    for k in ['point','line']:
        U={(q['a'],tuple(q[k]))for q in A}
        print(k,len(U),sorted(Counter(a for a,r in U).items()))
    for r in A: print(*(r[k]for k in ('m','h','t','r','a')),dict(Counter(r['point'])))
    for r in B:print('at 157',r['f'],dict(Counter(r['point'])))
    Path('pairs.json').write_bytes((json.dumps(dict(at2=A,at157=B),separators=(',',':'))+'\n').encode())
