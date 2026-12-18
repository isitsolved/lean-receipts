"""Degree-three maps and cyclic septics. Python 3.10+."""
from fractions import Fraction as Q
from math import gcd,isqrt
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")

def family(t):
    t=Q(t)
    c=t*t-t
    b=t*c
    d=(1-c)**2-4*b
    z=d/12
    a0=-(1-c)*b/2-d*d/48
    b0=b*b/4+d*(1-c)*b/24+d**3/864
    delta=t**7*(t-1)**7*(t**3-8*t*t+5*t+1)
    assert delta==-16*(4*a0**3+27*b0*b0) and delta
    rows=[]
    for x in (z,b+z,c+z):
        rows.append((x,6*x*x+2*a0,4*(x**3+a0*x+b0)))
    a=a0-5*sum(u for x,u,v in rows)
    b=b0-7*sum(v+x*u for x,u,v in rows)
    Delta=t*(t-1)*(t**3-8*t*t+5*t+1)**7
    assert Delta==-16*(4*a**3+27*b*b) and Delta
    def phi(r,s):
        assert s*s==r**3+a0*r+b0
        R=r+sum(u/(r-x)+v/(r-x)**2 for x,u,v in rows)
        S=s*(1-sum(u/(r-x)**2+2*v/(r-x)**3 for x,u,v in rows))
        assert S*S==R**3+a*R+b
        return R,S
    return a,b,Delta,z,phi

def conic(h):
    h=Q(h)
    t=(h+3/h)/4
    v=(h-3/h)/2
    if abs(t)==1:return
    a,b,delta,z,phi=family(t)
    r,s=phi(t-1+z,(t-1)**2*v/2)
    return t,a,b,delta,r,s

def branch(a,b,r,s):
    assert s*s==r**3+a*r+b and s
    m=(3*r*r+a)/(2*s)
    q=3*r-m*m
    D=-4*q*(m*m+q)**2+4*m**3*s+36*m*q*s-27*s*s
    assert D==-(4*a**3+27*b*b)/(s*s)
    P=3*q*q-36*s*m+4*m*m*q
    if not q or not P:return
    aa,bb,cc,dd=-27,32*m**3-108*s+36*q*m,4*m*m*q*q+4*q**3-108*s*s+72*q*m*s,8*q**3*s
    I=bb**2-3*aa*cc
    J=2*bb**3-9*aa*bb*cc+27*aa**2*dd
    assert 4*I**3-J**2==-64*27*aa**2*D*P**3
    return (aa,bb,cc,dd),4*I**3/(4*I**3-J**2)

def pencil(x,p):
    if x==None or x%p in (0,1):return None
    f=2401*x**5-441*x**4-3366*x**3+2430*x**2-2187*x+2187
    return f**3*(49*x*x+6*x+9)*(x+3)*pow(2**30*3**9*x**9*(x-1)**2,-1,p)%p

def inner(s,p):
    a,b=(s**3-9*s,3*s*s-3) if s!=None else (1,0)
    if (3*a+13*b)%p==0:return None
    return 3*(a-b)*pow(3*a+13*b,-1,p)%p

def tables(bound,inside):
    data={}
    for p in range(5,bound+1):
        if p==7 or any(p%i==0 for i in range(2,isqrt(p)+1)):continue
        L=[None]+list(range(p))
        data[p]={pencil(inner(i,p) if inside else i,p)for i in L}
    return data

def obstruction(y,data):
    for p,W in data.items():
        x=y.numerator*pow(y.denominator,-1,p)%p if y.denominator%p else None
        if x not in W:return p

if __name__=="__main__":
    a,b,d,z,phi=family(2)
    print('t=2',a,b,d)
    print('h=2',conic(2))
    t,a,b,d,r,s=conic(2)
    print('cubic,j/1728',branch(a,b,r,s))
    T=tables(250,True)
    U=tables(250,False)
    seen=set()
    n=0
    Tfail,Ufail=Counter(),Counter()
    for i in range(1,21):
        for j in range(1,21):
            if gcd(i,j)>1:continue
            for sign in (-1,1):
                h=Q(sign*i,j)
                W=conic(h)
                if not W:continue
                t,a,b,d,r,s=W
                if t in seen:continue
                seen.add(t)
                out=branch(a,b,r,s)
                if not out:continue
                y=out[1]
                n+=1
                Tfail[obstruction(y,T)]+=1
                u=obstruction(y,U)
                Ufail[u]+=1
                assert u is not None and u<=89
    assert n==388 and len(seen)==388 and None not in Tfail
    print('cases',n)
    print('inner',Tfail)
    print('absolute',Ufail)
