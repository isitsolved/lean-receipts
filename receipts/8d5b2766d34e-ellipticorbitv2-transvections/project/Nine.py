"""Inner S9 classes for three involutions (2^4,1) and one (3^3)."""
from itertools import permutations,product
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
I=bytes(range(9))
def mul(g,h):return h.translate(g+pad)
pad=bytes(247)
def inv(g):
    r=bytearray(9)
    for i,x in enumerate(g):r[x]=i
    return bytes(r)
def conj(g,h):return mul(mul(g,h),inv(g))
S=bytes([1,2,0,4,5,3,7,8,6])
T=inv(S)
cent=[bytes(3*p[i]+(j+a[i])%3 for i in range(3)for j in range(3)) for p in permutations(range(3))for a in product(range(3),repeat=3)]
assert all(conj(z,S)==S for z in cent) and len(set(cent))==162
def invol():
    def match(a,t):
        if not a:
            yield bytes(t)
        else:
            x=a[0]
            for i,y in enumerate(a[1:],1):
                t[x]=y;t[y]=x
                yield from match(a[1:i]+a[i+1:],t)
    for i in range(9):yield from match(I[:i]+I[i+1:],list(I))
def fix(g):return next(i for i,x in enumerate(g) if i==x)
def transit(g,h):
    return all(any(x//3!=k for t in (g,h)for x in t[k*3:k*3+3])for k in range(3))
def group(gs):
    a={I};L=[I]
    for g in L:
        for h in gs:
            v=mul(g,h)
            if v not in a:
                a.add(v);L.append(v)
    return len(a)
def spec(p):
    seen=set()
    c=[]
    for j in I:
        if j in seen:continue
        n=0
        while j not in seen:
            n+=1;seen.add(j);j=p[j]
        c.append(n)
    return tuple(sorted(c))
def cycles(u,p):
    left=set(u);cl=[]
    while left:
        j=min(left);l=[]
        while j in left:
            left.remove(j);l.append(j);j=p[j]
        assert j==l[0]
        cl.append(l)
    return cl
def table():
    V=set(invol())
    assert len(V)==945
    # normalize fixed point of first involution to zero
    raw={(g,h,mul(mul(h,g),T)) for g in V if g[0]==0 for h in V if transit(g,h) and mul(mul(h,g),T) in V}
    by0=[[z for z in cent if z[i]==0]for i in I]
    trans=[(z,inv(z)) for z in by0[0]]
    canon={}
    def change(t,z,u):return tuple(mul(mul(z,r),u) for r in t)
    for t in sorted(raw):
        if t in canon: continue
        for z,u in trans:
            q=change(t,z,u)
            assert q in raw and q not in canon
            canon[q]=(t,z)
    reps=sorted(set(t for t,z in canon.values()))
    ids={t:i for i,t in enumerate(reps)}
    def norm(t):
        w=by0[fix(t[0])][0]
        v,z=canon[change(t,w,inv(w))]
        return ids[v],mul(w,inv(z))
    def act(t,i):
        a,b=t[i:i+2]
        return norm(t[:i]+(mul(mul(a,b),a),a)+t[i+2:])
    edges=[[act(t,i)for t in reps]for i in (0,1)]
    a,b=[[r[0]for r in e]for e in edges]
    n=len(reps)
    assert sorted(a)==sorted(b)==list(range(n))
    w=[b[a[i]]for i in range(n)]
    v=[a[j]for j in w]
    assert all(w[w[w[i]]]==v[v[i]]==i and v[i]==b[a[b[i]]] for i in range(n))
    left=set(range(n));orb=[]
    while left:
        j=min(left);left.remove(j);u=[j]
        for x in u:
            for y in [a[x],b[x]]:
                if y in left:left.remove(y);u.append(y)
        c=[cycles(u,p)for p in (w,v,a)]
        size=group(reps[j])
        genus=1+(len(u)-sum(map(len,c)))//2
        print(j,len(u),size,genus,[dict(Counter(map(len,l)))for l in c],flush=True)
        orb.append(u)
    return reps,edges,orb
def projective():
    # F8=F2[t]/(t^3+t+1). Codes are three binary coefficients.
    def m(a,b):
        x=0
        while b:
            if b&1:x^=a
            a=(a<<1)^(11 if a&4 else 0)
            b>>=1
        return x
    P=[(i,1) for i in range(8)]+[(1,0)]
    def perm(a,b,c,d):
        assert m(a,d)^m(b,c)==1
        p=[]
        for x,y in P:
            X,Y=m(a,x)^m(b,y),m(c,x)^m(d,y)
            j,=[i for i,(u,v) in enumerate(P) if m(X,v)==m(Y,u)]
            p.append(j)
        return bytes(p)
    tr=[perm(*A)for A in [(1,1,0,1),(1,0,2,1),(0,2,5,0),(4,6,5,5)]]
    assert [spec(t)for t in tr]==[(1,2,2,2,2)]*3+[(3,3,3)]
    a,b,c,d=tr
    assert mul(mul(a,b),mul(c,d))==I and group(tr)==504
    print('SL2(8) witness',list(map(list,tr)))
if __name__=='__main__':
    r,e,o=table()
    assert len(o)==1 and len(r)==18 and group(r[0])==504
    projective()
