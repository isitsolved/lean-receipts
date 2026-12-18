"""Verify the rational invariant and its simple support in the downstairs norm."""
from Rational import Rational,K,sigma,integral
from Orbit import Ring
from Lift import octic,chart
from math import prod,gcd,isqrt
from functools import reduce

X=[0,0,0,1,0,1]
U=[0,0,0,-1,0,1]
A=[17,14,6,-8,-2]
def z(i):return sigma(i,K([0,1,0,0,0,0]))
def candidate(v):
    c=Rational(X,U)
    a=sum(d*(z(j)+(-z(2*j)))for d,j in zip(v[1:],(1,2,3,6)))
    b=-sigma(2,a)
    assert sigma(4,a)==b+(-a) and sigma(4,b)==-a
    factors=[c.scale(l,sigma(pow(j,-1,7),K(U))) for l,j in zip(c.L,c.labels)]
    assert c.mul(*factors)==c.scale(c.branch,7)
    g=[c.scale(c.branch,7*v[0])]
    for i in range(1,7):
        g.append(c.mul([sigma(i,b),sigma(i,a)],*(l for l,j in zip(factors,c.labels) if i*j%7<3)))
    return c,g

def homogeneous(c,w):
    out=[]
    for j,k in enumerate(w):
        out=c.add(out,c.scale(c.mul(*([[-1,-3,0,1]]*j+[[0,1,1]]*(len(w)-1-j))),k))
    return out

def verify():
    c,g=candidate(A)
    b,N=c.adj(g)
    R=c.branch
    assert len(N)==43 and R==[1,4,9,8,4,2,1]
    W=octic(A)
    Y=homogeneous(c,W)
    assert N==c.scale(c.mul(Y,R,R,R),7**3)
    print('branch',R)
    d=reduce(gcd,W)
    root=c.monicRoot(W)
    assert root and len(root)==5
    root=[int(x*isqrt(W[-1])) for x in root]
    assert c.mul(root,root)==W
    print('octic root',root)
    S=homogeneous(c,root)
    assert c.mul(S,S)==Y and len(S)==13
    print('degree-12 pullback root',S)
    derivative=[k*t for k,t in enumerate(S)][1:]
    assert c.coprime(S,R)
    assert c.coprime(S,derivative)
    assert c.coprime(S,b[0])
    for q in (11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101):
        m=Ring(q)
        if S[-1]%q and all(m.coprime(m.trim(S),m.trim(u))for u in [derivative,R,b[0]]):
            print('witness prime',q)
            rem=m.div(m.trim(b[0]),m.trim(S))[1]
            assert q==11 and rem==[3,5,9,4,6,4,3,5,6,10,2,1]
            print('adj0 mod q',rem)
            break
    else: raise AssertionError('no witness')
    return c,g,S,b[0]
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    verify()
    print('PASS')
