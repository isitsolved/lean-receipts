"""Exact test over Q with cyclotomic descent. Integral inputs only, coefficients low first."""
from Orbit import Cover, Ring
from fractions import Fraction
from math import gcd,lcm
from random import Random

class K:
    """Q[X]/Phi_7. Descend scalars immediately."""
    def __new__(cls,v):
        assert len(v)==6
        if not any(v[1:]):return v[0]
        a=super().__new__(cls)
        a.v=tuple(v)
        return a
    def __neg__(a):return K([-x for x in a.v])
    def __add__(a,b):
        if isinstance(b,K):return K([x+y for x,y in zip(a.v,b.v)])
        return K([a.v[0]+b,*a.v[1:]])
    __radd__=__add__
    def __mul__(a,b):
        if not isinstance(b,K):return K([x*b for x in a.v])
        c=[0]*7
        for i,x in enumerate(a.v):
            for j,y in enumerate(b.v):
                c[(i+j)%7]+=x*y
        return K([x-c[6] for x in c[:6]])
    __rmul__=__mul__
    def __eq__(a,b):return isinstance(b,K) and a.v==b.v
    def __hash__(a):return hash(a.v)

def sigma(i,x):
    if not isinstance(x,K):return x
    v=[0]*7
    for j,c in enumerate(x.v):v[i*j%7]=c
    return K([c-v[6]for c in v[:6]])

def integral(g):
    assert not any(isinstance(c,K) for c in g)
    return [int(c) if c==int(c) else c for c in g]

def rank(cols):
    basis={}
    for col in cols:
        den=lcm(*(c.denominator for c in col))
        a=[int(c*den) for c in col]
        while a:
            d=gcd(*a)
            a=[x//d for x in a]
            i=len(a)-1
            if i not in basis:
                basis[i]=a
                break
            b=basis[i]
            a=[x*b[-1]-y*a[-1] for x,y in zip(a,b)]
            while a and not a[-1]:a.pop()
    return len(basis)

class Rational(Cover):
    def sc(self,x):
        if isinstance(x,Fraction) and x.denominator==1:return x.numerator
        return x
    def coprime(self,a,b):
        def prim(f):
            den=lcm(*(c.denominator for c in f))
            z=[int(c*den) for c in f]
            d=gcd(*z)
            return [x//d for x in z]
        a,b=prim(a),prim(b)
        p=1000003
        if a and b and a[-1]%p and b[-1]%p:
            m=Ring(p)
            if m.coprime(m.trim(a),m.trim(b)):return True
        while b:a,b=b,prim(self.div(a,b)[1])
        return len(a)==1
    def __init__(self,x,u):
        def orbit(v):
            return [sigma(pow(i,-1,7),K(v)) for i in self.labels]
        super().__init__(0,orbit(x),orbit(u))
        self.branch=integral(self.branch)
    def vector(self,a,b):
        row=[K(coef) for coef in b]
        return [self.trim(a)]+[self.trim([sigma(i,c)for c in row]) for i in range(1,7)]
    def inv(self,x):
        if isinstance(x,K):raise TypeError('expected a rational scalar')
        if x==1 or x==-1:return x
        return Fraction(1)/x
    def rank(self,cols):
        # Rewrite the columns in a rational basis of invariant sections.
        rational=list(map(integral,cols[:5]))
        for power in range(2):
            for j in range(6):
                z=K([int(i==j)for i in range(6)])
                v=[]
                for i in range(1,7):
                    v=self.add(v,self.scale(cols[5+2*(i-1)+power],sigma(i,z)))
                rational.append(integral(v))
        return rank(rational)
    def adj(self,f):
        assert all([sigma(i,x)for x in f[1]]==f[i] for i in range(1,7))
        integral(f[0])
        b,n=super().adj(f)
        assert all([sigma(i,x)for x in b[1]]==b[i] for i in range(1,7))
        return [integral(b[0])]+b[1:],integral(n)

def control():
    rng=Random(1707)
    def vec(n):return [rng.randrange(-1,2)for _ in range(n)]
    for x,u in [([0,1,0,0,0,0],[1,0,0,0,0,0]),([0,0,0,0,1,-1],[2,1,0,0,0,0])]:
        c=Rational(x,u)
        h=c.vector(vec(5),[vec(6) for _ in range(2)])
        f=c.times(h,h)
        status,s=c.test(f)
        print(x,u,status,len(s or [])-1,flush=True)
        assert status=='trivial'
        f[0][0]+=1
        assert c.test(f)[0]=='norm'
    print('PASS: rational descent, two square controls and perturbations')

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    control()
