"""Ranks for weak inertia cases. Standard Python, no dependencies."""
from itertools import product
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x=(x<<1)^(11 if x&4 else 0)
        y>>=1
    return z
F=range(8)
planes=[(1,b,c) for b,c in product(F,repeat=2)]+[(0,1,c) for c in F]+[(0,0,1)]
dual=[(u,v,1) for u,v in product(F,repeat=2)]+[(u,1,0) for u in F]+[(1,0,0)]
def dot(p,l):return mul(p[0],l[0])^mul(p[1],l[1])^mul(p[2],l[2])
def incidence(v,w):
    return [sum((dot(x,y)==0)<<i for i,y in enumerate(w))for x in v]
def rank(v):
    piv={}
    for x in v:
        while x:
            t=x.bit_length()-1
            if t not in piv:
                piv[t]=x;break
            x^=piv[t]
    return len(piv)
def apply(A,x):
    y=0
    while x:
        j=x.bit_length()-1;y^=A[j];x^=1<<j
    return y
def orbits(X,r,pts):
    assert r in (1,2)
    P=list(product(X,F if r==2 else [0],F))
    W=planes if pts else dual
    out=[]
    for a,b,c in W:
        if pts:
            B={(a,b^mul(a,x),c^mul(a,z)^mul(b,y))for x,y,z in P}
        else:
            B={(a^mul(b,x)^mul(c,z),b^mul(c,y),c)for x,y,z in P}
        t=sum(1<<W.index(j) for j in B)
        if t not in out:out.append(t)
    assert sum(out)==(1<<73)-1
    return out
def report(X,r):
    for pts in [True,False]:
        A=incidence(planes,dual) if pts else incidence(dual,planes)
        source,target=orbits(X,r,pts),orbits(X,r,not pts)
        q=[apply(A,x) for x in source]
        assert rank(q+target)==len(target)
        assert rank(A)==28
        assert rank(A+target)-len(target)+rank(q)==28
        print(len(X),r,'D' if pts else 'DT',len(source),len(target),rank(A+target)-len(target),rank(q),rank(A+target)-len(target)+rank(q))
if __name__=='__main__':
    report([0],1)
    report([0,1],1)
    report([0],2)
