"""Verification for IsItSolved posed-3831. Python 3.10+, no dependencies.

Plane trees are tuples of children, () is a leaf. B is the
plane-to-binary map. unUpsilon follows Lin, Liu & Yan (arXiv:2409.01558,
section 2). The profile statistic itself never constructs a permutation.
Run python audit_trees.py 11. Run with assertions enabled.
"""
import sys
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb

@cache
def trees(n):
    if n==0: return ((),)
    return tuple((u,)+v for i in range(n) for u in trees(i) for v in trees(n-1-i))

def spine(u):
    # Include the incoming edge to u. u is internal.
    d=1
    while () not in u:
        d+=1
        u=u[0]
    return d

def profile(t,root=True):
    # Count marked vertices and collect intrinsic group sizes.
    leaves=t.count(())
    marked=int(not root and leaves>0)
    sizes=[]
    group=0
    for i,u in enumerate(t):
        if not u:
            if group: sizes.append(group)
            group=0
            continue
        x,b=profile(u,False)
        marked+=x
        sizes.extend(b)
        if i or root or leaves: group+=spine(u)
    if group+leaves: sizes.append(group+leaves)
    return marked,tuple(sorted(sizes))

def B(t):
    if not t: return None
    if () in t:
        j=t.index(())
        return B(t[:j]),B(t[j+1:])
    # All children internal. Follow first children to the first
    # vertex having a leaf child. Encode the side forests bottom-up.
    side=[]
    while () not in t:
        side.append(t[1:])
        t=t[0]
    r=side.pop()
    while side: r+= ((),)+side.pop()
    return B(t),B(r)

def undoB(b):
    if b is None: return ()
    l,r=map(undoB,b)
    if () not in l: return l+((),)+r
    while () in r:
        j=r.index(())
        l=(l,)+r[:j]
        r=r[j+1:]
    return (l,)+r

def unUpsilon(b):
    if b is None: return ()
    l,r=b
    if l is None: return (1,)+tuple(x+1 for x in unUpsilon(r))
    ll,lr=l
    a=unUpsilon((ll,r))
    k=len(a)+1
    return (k,)+a+tuple(k+x for x in unUpsilon(lr))

def avoids(p):
    for j,b in enumerate(p):
        c=min(p[j+1:],default=b)
        if any(c<a<b for a in p[:j]): return False
    return True

def runs(p,up):
    if not p: return ()
    a=[1]
    for x,y in zip(p,p[1:]):
        if (x<y)==up: a[-1]+=1
        else: a.append(1)
    return tuple(sorted(a))

def mirror(b):
    if b is None: return None
    return mirror(b[1]),mirror(b[0])

def flip(t):
    return undoB(mirror(B(t)))

def score(a):
    return sum(i//2 for i in a)

def odd(a):
    return sum(i%2 for i in a)

def matches(p,up):
    # Dynamic programming over prefixes, independent of the run calculation.
    a=b=0
    for x,y in zip(p,p[1:]):
        a,b=b,max(b,a+int((x<y)==up))
    return b

def test(n):
    c=Counter()
    joint=Counter()
    seen=set()
    for t in trees(n):
        m,sizes=profile(t)
        assert sum(sizes)==n
        b=B(t)
        assert undoB(b)==t
        p=unUpsilon(b)
        assert sorted(p)==list(range(1,n+1)) and avoids(p) and p not in seen
        seen.add(p)
        inv=tuple(p.index(j)+1 for j in range(1,n+1))
        u=flip(t)
        assert flip(u)==t
        m2,d2=profile(u)
        assert d2==runs(p,False)
        assert m==score(d2)==matches(p,False)
        assert m2==score(sizes)==matches(inv,True)
        assert (n-2*m,n-2*m2)==(odd(d2),odd(sizes))
        c[odd(d2),odd(sizes)]+=1
        joint[d2,sizes]+=1
        assert sizes==runs(inv,True),(t,p,sizes,runs(inv,True))
    assert len(seen)==comb(2*n,n)//(n+1)
    if n<=8: assert seen=={p for p in permutations(range(1,n+1)) if avoids(p)}
    assert all(joint[b,a]==v for (a,b),v in joint.items())
    if n==4:
        assert c=={(4,0):1,(2,2):8,(0,4):1,(2,0):2,(0,2):2}
        print("C4",sorted(c.items()))
    print(n,len(seen),"OK",flush=True)

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    for n in range(0,int(sys.argv[1] if len(sys.argv)>1 else 11)+1): test(n)

