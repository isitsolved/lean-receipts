"""Exact independent positivity checks. Pure Python integer polynomial arithmetic.

Fractions are intentionally left unreduced. This avoids relying on a CAS for
any cancellation. The six main tests multiply through by a larger, strictly
positive polynomial than the one used in the manuscript.
"""

def add(a,b):
    r=dict(a)
    for ij,c in b.items():
        r[ij]=r.get(ij,0)+c
        if not r[ij]:
            del r[ij]
    return r

def mul(a,b):
    d={}
    for i,c in a.items():
        for j,e in b.items():
            key=tuple(x+y for x,y in zip(i,j))
            d[key]=d.get(key,0)+c*e
    return {k:c for k,c in d.items() if c}

def const(c):
    if type(c) is not int:
        raise TypeError(c)
    return {(0,0,0,0):c} if c else {}

class Ratio:
    def __init__(self,p,q=None):
        self.p=p if isinstance(p,dict) else const(p)
        self.q=const(1) if q is None else q
    def __add__(self,other):
        r=R(other)
        return Ratio(add(mul(self.p,r.q),mul(self.q,r.p)),mul(self.q,r.q))
    __radd__=__add__
    def __neg__(self):
        return Ratio({k:-v for k,v in self.p.items()},self.q)
    def __sub__(self,other):
        return self+(-R(other))
    def __rsub__(self,other):
        return -self+other
    def __mul__(self,other):
        r=R(other)
        return Ratio(mul(self.p,r.p),mul(self.q,r.q))
    __rmul__=__mul__
    def __truediv__(self,other):
        r=R(other)
        assert r.p
        return Ratio(mul(self.p,r.q),mul(self.q,r.p))
    def __rtruediv__(self,other):
        return R(other)/self
    def __pow__(self,n):
        assert n==2
        return self*self

def R(r):
    return r if isinstance(r,Ratio) else Ratio(r)

def test(label,r,identity=False):
    origin=(0,0,0,0)
    assert min(r.q.values())>0 and r.q.get(origin,0)>0, label
    if identity:
        assert r.p=={},label
    else:
        assert r.p and min(r.p.values())>0, label
    print(label,'numerator terms',len(r.p),'constant',r.p.get(origin,0),
          'denominator terms',len(r.q),'constant',r.q[origin],flush=True)

u,v,z,s=(Ratio({tuple(int(i==j) for i in range(4)):1}) for j in range(4))

def weights(gap,extra):
    i=u if extra else (u+1)  # diagonal (0,0) is exactly 0
    j=i+gap
    a=j+z
    b=a+s
    n=a+b
    def lower(k): return (b+1)*(a-k)/(a*(b+1-k))
    def upper(k): return (a+1)*(b-k)/(b*(a+1-k))
    def prev(k): return k*(n-2*k+1)*(n-2*k+2)/((b-k+1)*(a-k+1)*(n-k+1))
    D=2-lower(i)*upper(j)-upper(i)*lower(j)
    L=(b+1)*((1+gap)*prev(i)+(1-gap)*prev(j))/(a*(n+2-i-j))
    if extra:
        L=L+2*(b+1)*gap**2/(a*(n+1-i-j)*(n-i))
    test('Liu diagonal' if not extra else 'off-diagonal (2)',D-L)

def c(k,m):return k*(k+2*m-1)/(m*(k+1))
def b(t,k,m):return 2*(2*t+2*k-1)*(t+k-1)/((2*t+k-1)*(k+2*m))
def r(t,k,m):return (k+1)**2*(k+2*m)*(5*t-2)/(5*t*k*(k+2)*(k+2*m-1))
def e(t,k):return (t+k)/(t+k-2)

def main():
    weights(R(0),False)
    weights(1+v,True)
    k,m=u+3,v+1
    test('small t, k>=3',2*c(k,m)-b(3*(k+m)-5,k,m))
    k=R(2)
    test('k=2,t=5',2*c(k,m)-b(5,k,m))
    test('k=2,t>=5',b(z+5,k-1,m+1)-b(z+5,k,m)/c(k,m))
    k,m=u+2,v+2
    t=3*(k+m)-5+z
    test('C identity',c(k,m)-1-c(k-1,m)*(1-1/c(k+1,m-1)),True)
    H=c(k+1,m-1)+s
    rho=r(t,k,m)
    tau=r(t,k-1,m)
    sigma=r(t,k+1,m-1)
    test('rho-1',rho-1)
    test('tau-1',tau-1)
    test('sigma-1',sigma-1)
    test('H-1/sigma',H-1/sigma)
    test('large pivot (5)',tau*e(t,k+1)*(H-rho)*(H-1/sigma)-rho*e(t,k)*(H-1)**2)
    k=u+1
    t=3*(k+m)-5+z
    test('base k=1',c(R(2),m-1)-r(3*(1+m)-5+z,R(1),m))
    test('large slope (6)',c(k+1,m-1)-(k+m)*(b(t,k+1,m-1)-r(t,k,m)*b(t,k,m)))

if __name__=='__main__':
    import sys
    if sys.flags.optimize:
        raise SystemExit("Run without optimization so that assertions are active.")
    main()
