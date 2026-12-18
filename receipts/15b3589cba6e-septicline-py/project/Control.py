"""Verify the genus-four contact on the exception. Python 3.10+, standard library."""
from itertools import product
from math import gcd
if not __debug__: raise RuntimeError("Run without -O")

def reduce7(v):
    return tuple(c-v[-1] for c in v[:-1])
zero=(0,)*6
one=(1,0,0,0,0,0)
def sigma(v,i):
    a=pow(i,-1,7)
    return reduce7([(v+(0,))[j*a%7] for j in range(7)])
def z(i):
    return sigma((0,1,0,0,0,0),i)
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def scale(n,a):
    return tuple(n*x for x in a)
def sub(a,b):
    return add(a,scale(-1,b))
def mul(a,b):
    c=[0]*7
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[(i+j)%7]+=x*y
    return reduce7(c)
xx=add(z(3),z(5))
uu=sub(z(5),z(3))
assert sigma(uu,2)==mul(xx,uu)
assert mul(sigma(xx,4),add(one,xx))==scale(-1,one)
assert len({sigma(xx,i) for i in range(1,7)})==6
basis=[sub(z(i),z(2*i%7)) for i in (1,2,3,6)]
assert all(add(add(a,sigma(a,2)),sigma(a,4))==zero for a in basis)
assert len({tuple(sum(a[j]*c for a,c in zip(basis,v))%2 for j in range(6))
            for v in product(range(2),repeat=4)})==16

class Ring:
    def __init__(self,v):
        self.v=v
    def __add__(self,b):
        return Ring([add(x,y) for x,y in zip(self.v,b.v)])
    def __neg__(self):
        return -1*self
    def __sub__(self,b):
        return self+(-b)
    def __rmul__(self,n):
        return Ring([scale(n,x) for x in self.v])
    def __mul__(self,b):
        r=[zero]*7
        for i,x in enumerate(self.v):
            if x!=zero:
                for j,y in enumerate(b.v):
                    if y!=zero:
                        h=(i+j)%7
                        r[h]=add(r[h],mul(mul(x,y),carry[i,j]))
        return Ring(r)
    def vanishes(self):
        return all(x==zero for x in self.v)

def form(a,T):
    # After multiplication of all four differentials by prod_j u_j(T-a_j)/dT
    b=sub(a,scale(T,sigma(a,4)))
    return Ring([zero]+[sigma(b,7-i) for i in range(1,7)])

def cubic(x,y,z,w):
    return (-x*x*x -x*x*y +2*x*x*z +x*x*w +5*x*y*y +6*x*y*z -x*y*w
            -2*x*z*w +4*y*y*y +y*y*z -3*y*z*z +y*z*w -z*z*z +z*z*w)

for T in range(16): # each of two carry polynomials has degree at most six
    p=mul(uu,sub(scale(T,one),xx))
    carry={}
    for i,j in product(range(7),repeat=2):
        c=one
        for k in range(1,7):
            if (i*k)%7+(j*k)%7>=7:
                c=mul(c,sigma(p,pow(k,-1,7)))
        carry[i,j]=c
    x,y,z0,w=[form(a,T) for a in basis]
    Y=x+y-z0
    X=Y+y-w
    S=z0-X-Y
    assert (S*S-7*X*Y).vanishes()
    assert cubic(x,y,z0,w).vanishes()
print("canonical relations verified")

def coeff(t):
    return 28+7*t-t*t,343+392*t+126*t*t+14*t**3+t**4,343*t+343*t*t+98*t**3+7*t**4
def G(t,l):
    a,b,c=coeff(t)
    return l**3+a*l*l+b*l+c
assert all(G(1,l)%3 for l in range(3))
R=[3087,2646,833,119,6]
J=[7411887,12201882,8451520,3231060,743281,104566,8827,420,9]
def evaluate(r,t):
    return sum(c*t**i for i,c in enumerate(r))
for t in range(11):
    for l in range(4):
        assert G(t,l)==cubic(t*t+14+7*t-l,l,t*t+7+7*t,-t*t+7+l)
    a,b,c=coeff(t)
    e=3*t*t+49*t+147
    d=49*t*(t+3)
    assert d**3-a*d*d*e+b*d*e*e-c*e**3==7*t*t*evaluate(R,t)**2
    assert 3*d*d-2*a*d*e+b*e*e==evaluate(J,t)
assert (3*9-49*3+147)!=0 and 147!=0

def trim(a):
    a=[x%5 for x in a]
    while a and not a[-1]: a.pop()
    return a
a=trim(J)
b=trim([0]+R)
assert len(a)==9 and len(b)==6
while b:
    while len(a)>=len(b):
        h=a[-1]*pow(b[-1],-1,5)%5
        a=trim([x-h*y for x,y in zip(a,[0]*(len(a)-len(b))+b)])
    a,b=b,a
assert len(a)==1
print("cubic, norm, derivative and coprimality verified")

# Evaluate at the split fibre T=67 over F_71.
from math import prod
def red(v):
    return sum(c*20**i for i,c in enumerate(v))%71
assert pow(20,7,71)==1
p=mul(uu,sub(scale(67,one),xx))
f=[1]+[red(sigma(p,pow(j,-1,7))) for j in range(1,7)]
assert 0 not in f and prod(f[j]**j for j in range(1,7))%71==23**7%71
values=[]
for r in range(7):
    wi=[(23*20**r)**i*pow(prod(f[j]**((j*i)//7) for j in range(1,7)),-1,71)%71 for i in range(7)]
    x,y,z0,w=[sum(red(v)*q for v,q in zip(form(a,67).v,wi))%71 for a in basis]
    Y=(x+y-z0)%71
    X=(Y+y-w)%71
    S=(z0-X-Y)%71
    t=S*pow(Y,-1,71)%71
    l=7*y*pow(Y,-1,71)%71
    assert G(t,l)%71==0
    values.append(((3*t*t+49*t+147)*l+49*t*(t+3))%71)
assert values==[19,3,35,60,23,35,62]
assert [pow(values[r]*values[(r+1)%7]*values[(r+5)%7],35,71) for r in (4,6)]==[70,1]
print("split fibre and nonzero cubic projection verified")
