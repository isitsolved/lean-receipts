"""Recover a translated degree-73 polynomial and its full sums in the plane."""
import Bound as H
from Angle import integral
H.attenuation=integral
from Bound import Q,comb,width,trits,ceil_root,height
from Recover import poly,trace,center,transformed,scale,lift,evaluate
from math import gcd
if not __debug__:raise SystemExit('enable assertions')
B=height(226,9493)
def precision(b,m=1):
    return max(trits(ceil_root(width(b,j)/m**2))for j in range(2,74))
def join(a,P,b,Q):
    return a+P*((b-a)*pow(P,-1,Q)%Q)
def reconstruct_values(z,t,b,k,m=1,extra=None):
    if not (len(z)==73 and 0<k and m>0 and gcd(3,m)==1):raise ValueError('input')
    M=3**k
    w=poly(z,k)
    if w[1]!=-t%M:raise ValueError('trace mismatch')
    if m!=1 and (extra is None or len(extra)!=74 or extra[0]%m!=1%m or (extra[1]+t)%m):
        raise ValueError('extra residue mismatch')
    c=Q(t,73)
    f=[1,-t]
    for j in range(2,74):
        # f(X+c)_j = f_j + delta.
        delta=sum(comb(73-i,j-i)*c**(j-i)*v for i,v in enumerate(f))
        a=w[j] if m==1 else join(w[j],M,extra[j],m)
        if (m*M)**2<width(b,j):raise ValueError('insufficient precision')
        q=a+m*M*((-delta-a)/(m*M)+Q(1,2)).__floor__()
        if 4*(q+delta)**2>=width(b,j):raise ValueError('interval violation')
        f.append(q)
    return f
def pair(z,t,m=1,extra=None):
    k=precision(B,m)
    l=precision(8*B)
    if not 0<=t<=36 or len(z)!=73 or len({v%3 for v in z})==1:
        raise ValueError('trace or primitivity')
    z=[x%(3**k)for x in z]
    f=reconstruct_values(z,t,B,k,m,extra)
    if any(evaluate(f,z,3**k)):raise ValueError('point root')
    while k<l:
        j=min(2*k,l)
        z=lift(f,z,k,j)
        k=j
    y=scale(transformed(z,3**l),2,3**l)
    g=reconstruct_values(y,9*t,8*B,l)
    if any(evaluate(g,y,3**l)):raise ValueError('line root')
    # Tr(y²)=8 Tr(z²)+Tr(z)².
    if g[2]!=8*f[2]+36*t*t:raise ValueError('incidence')
    return f,g
def high(z):
    # Control only.  T2(x)=289 and T2(Dx)=2313, so AM-GM bounds
    # every coefficient by (1+sqrt(2313/73))^73 < 7^73.
    assert 2313<36*73 and 2*7**73<3**230
    w=[center(a,3**230) for a in poly(z,230)]
    assert max(map(abs,w))<7**73
    return w
def main():
    print('Bound',B,'precisions',[(m,precision(B,m))for m in [1,157,256,40192]],precision(8*B),flush=True)
    t=1
    x=[-1]+[0]*72
    y=scale(transformed(x,3**230),2,3**230)
    a=high(x)
    b=high(y)
    assert a[:3]==[1,-1,-144]
    assert b[:3]==[1,-9,-1116]
    for m in [1,40192]:
        k=precision(B,m)
        first=[v%3**k for v in x[:-1]]
        z=first+[(-t-sum(first))%3**k]
        f,g=pair(z,t,m,[v%m for v in a] if m>1 else None)
        assert a==f and b==g
        print(m,k,'all 148 coefficients agree',f[2],g[2],flush=True)
    try: pair(x,2)
    except ValueError as e:assert str(e)=='trace mismatch'
    else:raise AssertionError('trace')
    print('negative trace test passed')
if __name__=='__main__':main()
