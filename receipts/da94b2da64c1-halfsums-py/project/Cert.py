from math import *
from fractions import Fraction as Q
import json
from pathlib import Path
assert __debug__
def mul(p,q):
    u=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):u[i+j]+=a*b
    return u
def ev(p,t):
    v=0
    for a in reversed(p):v=v*t+a
    return v
def der(p):return [j*x for j,x in enumerate(p)][1:]
def tr(p):
    t=[0]*len(p)
    for j,c in enumerate(p):
        a=c
        for i in range(j,-1,-1):
            t[i]+=(-1)**i*a*comb(j+35,j-i)
            a*=i
    return t
def cancel(A):
    G=gcd(*A)
    return [v//G for v in A]
def null(M):
    n=len(M)
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i])
        M[i],M[k]=M[k],M[i]
        a=M[i]
        for j in range(i+1,n):
            c=M[j][i]
            M[j]=[0]*(i+1)+cancel([M[j][t]*a[i]-c*a[t]for t in range(i+1,n+1)])
    ans=[1]
    for row in reversed(M):
        v=sum(a*b for a,b in zip(row[-len(ans):],ans))
        ans=cancel([-v]+[x*row[-len(ans)-1] for x in ans])
    return ans
def square(X):
    p=[1]
    for x in X:p=mul(p,[x*x,-2*x,1])
    return p
def quotient(p,q):
    assert q[-1]==1
    r=list(p);a=[]
    while len(r)>=len(q):
        z=r[-1];a.append(z)
        r[-len(q):]=[x-z*y for x,y in zip(r[-len(q):],q)]
        r.pop()
    assert not any(r)
    return a[::-1]
def cert(R,X,Y):
    v=mul([R,-1],square(X))
    b=[tr([0]*i+v)for i in range(2*len(Y)+1)]
    M=[[ev(der(t) if d else t,r)for t in b] for r in Y for d in (0,1)]
    u=null(M)
    if u[0]<0:u=[-a for a in u]
    p=mul(v,u);q=tr(p)
    assert tr(q)==p
    z=quotient(q,square(Y))
    return p,q,u,z
def shift(p,a):
    return [sum(c*comb(j,i)*a**(j-i) for j,c in enumerate(p) if j>=i)for i in range(len(p))]
