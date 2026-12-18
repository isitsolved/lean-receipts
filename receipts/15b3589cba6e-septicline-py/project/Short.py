"""13 rational coefficients. Determinantal divisors over Q, without factoring."""
from itertools import combinations
from functools import lru_cache
from Rational import K, sigma, Rational,integral
from math import gcd,lcm

def primitive(v):
    d=lcm(*(c.denominator for c in v))
    z=[int(c*d)for c in v]
    t=gcd(*z)
    return [x//t for x in z]
def pgcd(c,a,b):
    if not b:return a
    if not a:return primitive(b)
    if c.coprime(a,b):return [1]
    while b:a,b=b,primitive(c.div(a,b)[1])
    return primitive(a)

def components(v):
    if isinstance(v,K):return v.v
    return (v,0,0,0,0,0)

def test(c,g,full=False):
    """g stands for R times f. R is the degree-six monic branch polynomial."""
    assert len(g)==7 and len(g[0])<=7 and all(len(u)<=4 for u in g[1:])
    R=c.branch
    assert not c.div(g[0],R)[1]
    for i in range(1,7):
        assert not c.div(g[i],c.mul(*(l for j,l in zip(c.labels,c.L)if i*j%7<3)))[1]
    if not any(g[1:]):return False
    b,n=c.adj(g)
    q=c.exact(n,c.mul(R,R,R))
    if not c.coprime(q,R):return False
    s=c.monicRoot(q)
    if not s:return False
    if not full and len(s)==13 and c.coprime(s,b[0]):return True
    @lru_cache(None)
    def minor(rows,cols):
        if not rows:return [1]
        r=rows[0]
        v=[]
        for l,j in enumerate(cols):
            k=(r-j)%7
            t=c.mul(g[k],c.table[k,j],minor(rows[1:],cols[:l]+cols[l+1:]))
            v=c.add(v,c.scale(t,(-1)**l))
        return v
    def weight(rows):return sum(3 for i in rows if i)
    for k in range(1,7):
        a=[]
        inf=None
        inds=list(combinations(range(7),k))
        for rows in inds:
            for cols in inds:
                m=minor(rows,cols)
                if not m:continue
                degree=6*k+weight(cols)-weight(rows)
                assert degree>=len(m)-1
                e=degree+1-len(m)
                inf=e if inf is None else min(inf,e)
                # Take the common factors of all conjugates by using six components.
                for v in zip(*map(components,m)):
                    a=pgcd(c,a,c.trim(v))
                if inf==0 and len(a)==1+6*max(0,k-4):break
            if inf==0 and len(a)==1+6*max(0,k-4):break
        assert inf is not None
        a=c.exact(a,c.mul(*([R]*max(0,k-4))))
        if inf%2 or not c.monicRoot(a):return False
    return True

def vector(x,u,r,a,b):
    c=Rational(x,u)
    h=c.mul(*(l for j,l in zip(c.labels,c.L)if j%7<3),[K(b),K(a)])
    g=[c.scale(c.branch,r)]+[[sigma(i,d) for d in h]for i in range(1,7)]
    return c,g

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    from Check import candidate,A,X,U
    c,g=candidate(A)
    assert test(c,g) and test(c,g,True)
    h=c.exact(g[1],c.mul(c.L[0],c.L[1]))
    assert len(h)==2
    v=vector(X,U,119,components(h[1]),components(h[0]))
    assert v[1]==g and test(*v)
    print('positive input',119,components(h[1]),components(h[0]))
    g[0]=c.add(g[0],c.branch)
    assert not test(c,g)
    assert not test(c,[c.branch]+[[] for _ in range(6)])
    print('PASS: full and short tests, perturbation and constant')
