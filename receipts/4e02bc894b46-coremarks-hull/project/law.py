"""Exact limiting mark law. Python 3.11+, standard library only."""
from fractions import Fraction as Q
from math import factorial
from functools import lru_cache
import sys
if not __debug__: raise RuntimeError("Enable assertions")
def rows(s):
    for i,d in enumerate(s):
        for j in range(1,min(2,d)+1):yield i,j
def move(s,x):
    i,j=x
    return (s[0]-j,s[1]) if i==0 else (s[0],s[1]-j)
def both(s,x,y):
    i,j=x;k,l=y
    if i==k:return move(s,(i,max(j,l)))
    return move(move(s,x),y)
def dot(a,b):
    return a[0]*b[1]+a[1]*b[0]
# f(s), probabilities of finishing with first edge i, weighted cross sum
@lru_cache(None)
def tables(s):
    r=sum(s)
    if r==0:return Q(1),(Q(0),Q(0)),Q(0)
    out=[(x,move(s,x)) for x in rows(s)]
    f=sum(tables(t)[0] for x,t in out)/r
    H=[Q(0),Q(0)]
    J=Q(0)
    if min(s):
        for (i,d),t in out:
            g,u,w=tables(t)
            if min(t)==0:H[i]+=g/r
            else:
                for k in range(2):H[k]+=u[k]/r
                J+=w/r
        assert sum(H)==f
        for (i,d),t in out:
            if min(t)==0:J+=tables(t)[0]*H[1-i]/r
    return f,tuple(H),J
def local(s):
    # Return r^2 times the two mark probabilities with mark unspecified / mark 3.
    D=C=Q(0)
    for x in rows(s):
        X=move(s,x)
        f,h,_=tables(X)
        for y in rows(s):
            Y=move(s,y)
            W=both(s,x,y)
            g,k,_=tables(Y)
            u,v,_=tables(W)
            w=(u-f)*(u-g)
            c=dot([v[i]-h[i] for i in range(2)],[v[i]-k[i] for i in range(2)]) if min(W) else Q(0)
            assert 0<=c<=w
            D+=w;C+=c
        i,j=x
        for d in range(3,min(j+2,s[i])+1):
            W=move(s,(i,d))
            u,v,z=tables(W)
            w=(1-f)*u
            c=z-dot(h,v) if min(W) else Q(0)
            assert 0<=c<=w
            D+=2*w;C+=2*c
    return D,C

def masses(N):
    U=[Q(1)]
    D=[Q(0)];C=[Q(0)]
    for r in range(1,N+1):
        a=b=u=Q(0)
        for i in range(r//2+1):
            s=i,r-i
            m=1 if i*2==r else 2
            d,c=local(s);f=tables(s)[0]
            a+=m*d;b+=m*c;u+=m*(2*f-f*f)
        U.append(u);D.append(a);C.append(b)
        w=lambda j:U[j] if j>=0 else 0
        assert a==(4*r-2)*w(r-1)+(4*r-8)*w(r-2)-4*w(r-3)-2*w(r-4)-r*r*u,r
    return D,C

def rays(N,M):
    # Stage r holds (b,Y,Z) at r+1 and r+2 with a common denominator.
    # coeff[r] represents b_r with denominator (M!)^2 / ((r-1)!)^2.
    for i in range(6):
        V=[int(i==j) for j in range(6)]
        a,b=V[:3],V[3:]
        coeff=[0]*(N+1)
        for r in range(M,0,-1):
            v=a[0]+b[0];u=b[1]+a[2]
            c=[2*r*v+2*u,r*r*v+2*r*u,r*r*b[0]+2*r*u]
            a,b=c,[r*r*y for y in a]
            if r<=N:coeff[r]=c[0]
        den=2*(b[1]+a[2])
        if den:
            yield [Q(coeff[r]*factorial(r-1)**2,den) for r in range(1,N+1)]
        else:assert not any(coeff)

def main(N=120,M=700):
    assert M>=N>=8
    D,C=masses(N)
    for r in range(1,10):
        if r<=N: print('r',r,'all',D[r],'three',C[r])
    v=list(rays(N,M));assert len(v)>0
    def bound(A):
        return min(sum(b*a for b,a in zip(col,A[1:])) for col in v)
    low=bound(C);two=bound([a-b for a,b in zip(D,C)])
    high=1-two
    assert 0<low<=high<1
    print('cutoffs',N,M,'rays',len(v))
    for k in [6,10,14,18,24,30]:
        print('P3 units 10^(-%d)'%k,low*10**k//1,-((-high)*10**k//1))
    print("uncertainty below",float(high-low)*1.01)
    return low,high
if __name__=="__main__":main(*map(int,sys.argv[1:]))

