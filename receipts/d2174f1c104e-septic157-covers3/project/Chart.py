"""Gram chart for marked cyclotomic sextuples. All rows use theta_i=z^(2^i)+z^(-2^i)."""
import numpy as np
from itertools import product
from math import gcd
if not __debug__: raise RuntimeError("Enable assertions")
B=np.eye(3,dtype=np.int64)
one=-B.sum(axis=0)
def s(x):return np.roll(x,1,axis=-1)
def m(x,y):
    # theta_i^2=2+theta_(i+1), theta_i theta_(i+1)=theta_i+theta_(i+2)
    d=x*y
    f=x*s(s(y))+s(s(x))*y
    return s(d)-2*d.sum(axis=-1,keepdims=True)+f+s(s(f))
def norm(x):
    v=m(m(x,s(x)),s(s(x)))
    assert np.all(v==v[...,0:1])
    return -v[...,0]
def form(a):return 5*a.sum(axis=-1)**2-14*(a*a).sum(axis=-1)
def domain(H):
    # quotient cyclic permutation of the three coefficients and sign of r
    return np.array([(i,j,k,b) for i in range(-H,H+1) for j in range(i,H+1)
                     for k in range(i+1,H+1) for b in range(1,H+1)
                     if gcd(i,j,k,b)==1 and 7*b*b!=5*(i+j+k)**2-14*(i*i+j*j+k*k)],dtype=np.int64)
def data(A):
    a=A[:,:3];w=A[:,3]
    u=7*w*w-form(a);v=2*norm(a)
    h=a*u[:,None]+v[:,None]*one;r=w*u
    g=np.gcd.reduce(np.column_stack([h,r,v]),axis=1)
    return h//g[:,None],r//g,v//g
def factor(p):
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)])
    root=np.full(p,-1,dtype=np.int64)
    t=np.arange(p)
    root[t*t%p]=t
    return inv,root
def gram(h,p):
    # M^t G M in the normal basis, by trace
    C=np.empty((3,3,3),dtype=np.int64)
    for i,j in product(range(3),repeat=2):
        v=m(B[i],s(B[j]))+m(B[j],s(B[i]))
        C[:,i,j]=7*v-2*v.sum()
    return ((h@C.reshape(3,9)).reshape(-1,3,3)+7*B-2)%p
def point(C,p,inv,root):
    # In a plane i,j through the last basis vector solve the quadratic for X_j.
    P=np.zeros((len(C),3),dtype=np.int64)
    for j in range(3):
        t=C[:,j,j]==0
        P[t]=B[j]
    I=np.flatnonzero(~P.any(axis=1))
    for k in range(p+1):
        if not len(I):break
        u,v=(1,k) if k<p else (0,1)
        a=C[I,2,2]; b=(u*C[I,0,2]+v*C[I,1,2])%p
        c=(u*u*C[I,0,0]+2*u*v*C[I,0,1]+v*v*C[I,1,1])%p
        d=root[(b*b-a*c)%p]
        ok=d>=0
        P[I[ok],0]=u;P[I[ok],1]=v;P[I[ok],2]=((d[ok]-b[ok])*inv[a[ok]])%p
        I=I[~ok]
    assert not len(I)
    assert np.all(np.einsum('ni,nij,nj->n',P,C,P)%p==0)
    return P
def matrix():
    M=np.zeros((6,7),dtype=np.int64)
    for i in range(3):
        j=2**i
        M[i,j]=M[i,-j]=1
        M[i+3]=M[i]+2*sum(np.roll(M[i],k) for k in (1,2,4))
    return M[:,1:6]-M[:,6:7]
def branch(h,r,p,inv,root):
    x,y,z=h,s(h),s(s(h))
    L=(one-m(x,x))%p
    assert np.all(norm(L)%p!=0)
    # e_0^perp. Each row of A+delta B' represents one Galois orbit.
    u=(m(x,z)-y)%p;v=r[:,None]*one
    A=[(-m(x,u)-m(z,L))%p,u,L]
    D=[-m(x,v)%p,v,np.zeros_like(v)]
    def back(Y):
        return np.stack([sum(m(B[(i+j)%3]-2*one,Y[j]) for j in range(3)) for i in range(3)],axis=1)%p
    C=gram(h,p)
    P=point(C,p,inv,root)
    if p%7==1:
        def hits(T,L=slice(None)):return norm((T+m(x[L],s(T))+m(z[L],s(s(T))))%p)%p==0
        I=np.flatnonzero(hits(P))
        S=P[I].copy()
        pivot=np.argmax(S!=0,axis=1)
        for k in range(7):
            if not len(I):break
            W=(B[(pivot+1)%3]+k*B[(pivot+2)%3])%p
            U=np.einsum('ni,nij->nj',W,C[I])%p
            R=((U*W).sum(axis=1)[:,None]*S-2*(U*S).sum(axis=1)[:,None]*W)%p
            P[I]=R
            keep=hits(R,I)
            I,S,pivot=I[keep],S[keep],pivot[keep]
        assert not len(I)
    i=np.argmax(P!=0,axis=1)
    J=np.arange(len(P))
    def pencil(Y):
        def f(j):
            return (Y[J,j]*P[J,i,None]-Y[J,i]*P[J,j,None])%p
        return f((i+1)%3),f((i+2)%3)
    a,c=pencil(back(A));b,d=pencil(back(D))
    # Move infinity away from the support (only relevant when p=1 mod 7).
    for k in range(7):
        den=(m(c,c)+7*m(d,d))%p
        n=norm(den)%p
        bad=n==0
        if not bad.any():break
        assert p%7==1
        c[bad]=(c[bad]+a[bad])%p;d[bad]=(d[bad]+b[bad])%p
    assert np.all(n!=0)
    e=m(s(den),s(s(den)))%p*inv[n,None]%p
    u=m((m(a,c)+7*m(b,d))%p,e)%p
    v=m((m(b,c)-m(a,d))%p,e)%p
    assert np.all(norm(v)%p!=0)
    assert np.all((m(u-s(u),u-s(u))+7*m(v-s(v),v-s(v))-14*m(x-one,m(v,s(v))%p))%p==0)
    return np.hstack((u,v))@matrix()%p
def reduce(T,p):
    h,r,v=T
    inv,rt=factor(p)
    x=h%p*inv[v%p,None]%p
    a=r%p*inv[v%p]%p
    ok=(a!=0)&(norm(one-m(x,x)%p)%p!=0)
    return np.flatnonzero(ok),branch(x[ok],a[ok],p,inv,rt)
if __name__=='__main__':
    A=domain(6)
    T=data(A)
    h,r,v=T
    print(len(A),A[:3],h[:3],r[:3],v[:3])
    for p in (3,5,11,13,17,19,23,29,31,37,43,191):
        ii,V=reduce(T,p);print(p,len(ii),V[:2])
