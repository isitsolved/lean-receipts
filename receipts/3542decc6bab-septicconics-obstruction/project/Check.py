"""Independent check of every witness. No import of the Gram chart or search program."""
from pathlib import Path
from math import gcd
from itertools import product
import sys,time
from Verify import Model,root,mul,np
from Discriminant import determinant
if not __debug__:raise SystemExit('enable assertions')
def canonical(H):
    for a,b,c in product(range(-H,H+1),repeat=3):
        if not ((a,b,c)<(b,c,a) and (a,b,c)<(c,a,b)):continue
        for w in range(1,H+1):
            if gcd(a,b,c,w)==1 and 7*w*w!=10*(a*b+b*c+c*a)-9*(a*a+b*b+c*c):
                yield a,b,c,w
def raw(A):
    a,b,c,w=A.T
    N=a**3+b**3+c**3+3*(a*a*b+b*b*c+c*c*a)-4*(a*b*b+b*c*c+c*a*a)-a*b*c
    U=7*w*w+9*(a*a+b*b+c*c)-10*(a*b+b*c+c*a)
    B=np.stack([a*U,b*U,c*U,w*U,2*N],axis=1)
    g=np.gcd.reduce(B,axis=1)
    assert np.all(B[:,3]*B[:,4]!=0)
    return B//g[:,None]
def cross(M,R,V):
    # Check every conjugate of h directly via oriented cross ratios. This also
    # proves that the conic reduction and this P^1 tuple are isomorphic.
    p=M.p
    a,b,c,r,d=R.T
    assert np.all((d%p!=0)&(r%p!=0))
    def pt(i):return V@M.Z[[(i*j)%7 for j in range(1,6)]]%p
    def theta(i):return M.Z[i%7]+M.Z[-i%7]
    P=[pt(i) for i in range(7)]
    for i in range(1,7):
        for j in range(1,i):assert np.all((P[i]!=P[j]).any(axis=1))
    for k in M.reps:
        lhs=M.times((P[k]-P[-k])%p,(P[2*k%7]-P[-2*k%7])%p)
        rhs=M.times((P[k]-P[2*k%7])%p,(P[-k]-P[-2*k%7])%p)
        h=(R[:,:3]@np.array([theta(k),theta(2*k),theta(4*k)]))%p
        assert np.all((M.times(lhs,h)+2*(d%p)[:,None]*rhs)%p==0)
def sums(M,V,F):
    p=M.p
    # Check all quartics from their derivative and the two character series.
    V,ix,back=np.unique(V,axis=0,return_index=True,return_inverse=True)
    assert np.array_equal(F,F[ix][back.reshape(-1)])
    F=F[ix]
    assert np.array_equal(F[:,3],determinant(M,V))
    step=max(1,48000//(p*p))
    table=np.array([[mul(i,j) for j in range(8)]for i in range(8)])
    for i in range(0,len(F),step):
        T=V[i:i+step]
        a,e,b,D=F[i:i+step].T
        u,v=(1^M.arrays(T,1)).T
        assert np.array_equal(u,a) and np.array_equal(table[v,D],b)
        g,h=M.arrays(T,2).T
        assert np.array_equal(u^g,e) and np.array_equal(table[v^h,D],e)
    return len(V)
def verify(H):
    t=time.time()
    with np.load('w%d.npz'%H,allow_pickle=False) as Z:
        A=Z['A'].astype(np.int64)
        W=Z['W'].astype(np.int64)
    assert np.array_equal(A,np.array(list(canonical(H))))
    assert W.shape==(len(A),10)
    R=raw(A)
    assert np.all((W[:,0]>0)&(W[:,0]<512))
    assert np.all((W[:,6:]>=0)&(W[:,6:]<8))
    for f in np.unique(W[:,6:],axis=0).tolist():assert not any(root([1,*f],x) for x in range(8))
    print("domain and root tests",len(A),flush=True)
    for p in sorted(set(W[:,0].tolist())):
        I=W[:,0]==p
        M=Model(p)
        V=W[I,1:6]
        assert np.all((V>=0)&(V<p))
        cross(M,R[I],V)
        n=sums(M,V,W[I,6:])
        print(p,len(V),n,round(time.time()-t,1),flush=True)
    print("verified",len(A),flush=True)
if __name__=='__main__':verify(int(sys.argv[1]))
