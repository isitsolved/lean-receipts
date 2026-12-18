"""Exact univariate invariants for the conic family. Ascending coefficients."""
from math import gcd, comb
assert __debug__
class Poly(tuple):
    def __new__(cls,x):
        a=list(x) if not isinstance(x,int) else [x]
        while a and not a[-1]: a.pop()
        return super().__new__(cls,a)
    def __add__(a,b):
        b=Poly(b)
        if len(a)>len(b):return b+a
        return Poly([x+y for x,y in zip(a,b)]+list(b[len(a):]))
    __radd__=__add__
    def __mul__(a,b):
        b=Poly(b)
        c=[0]*(len(a)+len(b))
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b): c[i+j]+=x*y
        return Poly(c)
    __rmul__=__mul__
    def __neg__(a):return a*(-1)
    def __sub__(a,b):return a+(-Poly(b))
    def __rsub__(a,b):return b+(-a)
    def __pow__(a,n):return Poly(1) if n==0 else (a**(n//2))*(a**(n//2)) if n%2==0 else a*(a**(n-1))
    def __call__(a,t):
        b=0
        for c in reversed(a):b=b*t+c
        return b
    def __floordiv__(a,b):
        b=Poly(b); q=[0]*(len(a)-len(b)+1);r=list(a)
        for i in reversed(range(len(q))):
            q[i],rem=divmod(r[i+len(b)-1],b[-1]);assert not rem
            for j,y in enumerate(b):r[i+j]-=y*q[i]
        assert not any(r)
        return Poly(q)
    def diff(a):
        return Poly(c*i for i,c in enumerate(a) if i>0)
    def mod(a,p):
        return Poly(c%p for c in a)
    def degree(a):
        return len(a)-1
    def monic(a,p):
        return (a*pow(a[-1],-1,p)).mod(p)
    def mgcd(a,b,p=1009):
        a,b=a.mod(p),b.mod(p)
        while b:
            if len(a)<len(b):a,b=b,a
            if not b:break
            r=list(a);d=pow(b[-1],-1,p)
            for i in reversed(range(len(a)-len(b)+1)):
                q=(r[i+len(b)-1]*d)%p
                for j,y in enumerate(b):r[i+j]=(r[i+j]-y*q)%p
            a,b=b,Poly(r)
        return a.monic(p)
    def order(a,u):
        n=0
        while a(u)==0:
            a=a//Poly([-u,1]);n+=1
        return n

t=Poly([0,1])
g=t**3-8*t**2+5*t+1
c=t*(t-1)
b=t*c
d=(1-c)**2-4*b
A0=-72*(1-c)*b-3*d*d
B0=432*b*b+72*d*(1-c)*b+2*d**3
X=12*(t-1)+d
A,B=A0,B0
D=(t-1)**2*(t+1)
R=D**2*X
for v in [d,12*b+d,12*c+d]:
    u=6*v*v+2*A0
    z=4*(v**3+A0*v+B0)
    A-=5*u
    B-=7*(z+v*u)
    e=D//((X-v)//12)
    R+=(u*e*D)//12+(z*e*e)//144
R=R//(t-1)**4
assert -16*(4*A**3+27*B**2)==12**6*t*(t-1)*g**7
r=R
A*= (t+1)**4
B*= (t+1)**6
delta=-16*(4*A**3+27*B**2)
F=r**3+A*r+B
k=3*r*r+A
Q=12*r*F-k**2
u=8*F**2
I=(32*k**3-108*u+36*Q*k)**2+81*(4*k*k*Q*Q+4*Q**3-108*u*u+72*Q*k*u)
P=3*Q**2-36*k*u+4*k*k*Q
U=I**3
V=-729*1728*F**2*delta*P**3
S=Poly([-1,-3,-1,6,8,0,-7,-3])
assert R==Poly([-11,4,-4,-46,-8,32,25])
assert R(1)==-8 and A(1)==-3*16 and B(1)==2*64
assert A[-1]==-3 and B[-1]==2 and A.degree()==12 and B.degree()==18
assert F==432*(4*t*t-3)*(t-1)**2*S**2
aa=-27
bb=32*k**3-108*u+36*Q*k
cc=4*k*k*Q*Q+4*Q**3-108*u*u+72*Q*k*u
dd=8*Q**3*u
Y=2*bb**3-9*aa*bb*cc+27*aa**2*dd
assert 4*(U-V)==Y**2
U=U//(t+1)**12
V=V//(t+1)**12
assert U==(I//(t+1)**4)**3 and 4*(U-V)==(Y//(t+1)**6)**2
assert (U.degree(),V.degree(),P.degree())==(204,203,48)
assert V==-729*1728*12**6*432**2*t*(t-1)**5*(4*t*t-3)**2*S**4*g**7*P**3
rad=t*(t-1)*(4*t*t-3)*S*g*P
assert all(a.mod(1009).degree()==a.degree() for a in (rad,U,V))
assert rad.mgcd(rad.diff())==Poly(1) and U.mgcd(V)==Poly(1)
# Orbit counts on k-subsets by averaging fixed sets of powers.
def cycles(ls,i):
    return [x//gcd(x,i) for x in ls for _ in range(gcd(x,i))]
def fixed(ls,i,k):
    f=Poly(1)
    for z in cycles(ls,i): f=f*(1+t**z)
    return f[k]
def count(ls,n,k):
    b=sum(fixed(ls,i,k) for i in range(n))
    assert b%n==0
    return b//n
def genus(k):
    c=count([1]*3+[3]*5,3,k)+count([2]*9,2,k)+count([2,7,9],126,k)
    r=comb(18,k)-c
    assert r%2==0
    return 1+r//2
L=[genus(k)for k in range(1,10)]
print("Subset genera",L)
assert L==[0,5,51,204,633,1386,2435,3336,3751]
assert len(cycles([2,7,9],63))==17
assert max(len(cycles([2,7,9],i))for i in range(1,126)if i!=63)==12
def defect(e):
    return sum(d-gcd(e,d) for d in (2,7,9))
for poles,degree,expected in [({1:2,5:1,2:2,4:7,7:3,3:48},204,(394,1180)),({1:4,5:2,4:16,7:6,3:96},408,(791,2371))]:
    assert sum(e*k for e,k in poles.items())==degree
    defect_sum=sum(defect(e)*k for e,k in poles.items())
    assert defect_sum%2==0
    result=tuple(1+f*(defect_sum//2-18)for f in (1,3))
    assert result==expected
    print("Degree",degree,"absolute defect",defect_sum,"genera",result)
print("PASS conic genera")
