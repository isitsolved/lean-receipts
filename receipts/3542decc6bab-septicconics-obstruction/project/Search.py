"""Sieve the projective parameter space. Record an explicit local witness per exclusion."""
from Chart import *
from pathlib import Path
import sys,time
from Box import finite,root
def run(H,top):
    t=time.time()
    A=domain(H)
    T=data(A)
    W=np.zeros((len(A),10),dtype=np.int16)
    print("domain",H,len(A),flush=True)
    mask=np.array([not any(root([1,*w],x)for x in range(8)) for w in product(range(8),repeat=4)])
    for p in range(3,top+1,2):
        if p==7 or any(p%i==0 for i in range(2,p)):continue
        L=np.flatnonzero(W[:,0]==0)
        if not len(L):break
        for start in range(0,len(L),20000):
            I=L[start:start+20000]
            ii,V=reduce(tuple(t[I] for t in T),p)
            if not len(ii):continue
            if p<=19:
                R,back=np.unique(V,axis=0,return_inverse=True)
                F=finite(R,p)[back.reshape(-1)]
            else:F=finite(V,p)
            assert np.all(F[:,3]>0)
            bad=mask[F@np.array([512,64,8,1])]
            J=I[ii[bad]]
            W[J,0]=p;W[J,1:6]=V[bad];W[J,6:]=F[bad]
        n=(W[:,0]==0).sum()
        print(p,'remaining',n,round(time.time()-t,2),flush=True)
        if n<20 or p>=top-2 or p in (13,31,59):
            np.savez_compressed('w%d.npz'%H,A=A.astype(np.int16),W=W)
    print(A[W[:,0]==0][:30],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
