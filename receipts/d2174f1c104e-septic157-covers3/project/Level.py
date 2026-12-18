"""Necessary local conditions for the specified level 157 data."""
from Search import *
def level(H):
    z=np.arange(-H,H+1,dtype=np.int64)
    parts=[]
    for b in (1,2,4,7,8,11,13,14):
        grid=[z[z%15==b*r%15] for r in (8,9,4)]
        A=np.stack(np.meshgrid(*grid,indexing='ij'),axis=-1).reshape(-1,3)
        Q=form(A)
        idx=np.argsort(Q%157)
        v=Q[idx]%157
        for w in range(b,H+1,15):
            q=7*w*w%157
            J=idx[v.searchsorted(q):v.searchsorted(q,'right')]
            U=7*w*w-Q[J]
            ok=np.zeros(len(U),dtype=bool)
            a=np.abs(U)
            while np.any((a!=0)&(a%157==0)):
                I=(a!=0)&(a%157==0)
                a[I]//=157
                ok[I]=~ok[I]
            J=J[ok]
            T=np.column_stack([A[J],np.full(len(J),w,dtype=np.int64)])
            parts.append(T[np.gcd.reduce(T,axis=1)==1])
    return np.concatenate(parts)
def runlevel(H):
    A=level(H)
    T=data(A)
    W=np.zeros((len(A),10),dtype=np.int16)
    t=time.time()
    print('level',H,len(A),flush=True)
    mask=np.array([not any(root([1,*w],x)for x in range(8)) for w in product(range(8),repeat=4)])
    primes=[p for p in range(11,248,2) if p!=157 and all(p%d for d in range(2,p))]
    for p in sorted(primes,key=lambda p:p*(6 if p%7 in (3,5) else 1)):
        L=np.flatnonzero(W[:,0]==0)
        if not len(L):break
        for start in range(0,len(L),20000):
            I=L[start:start+20000]
            ii,V=reduce(tuple(t[I] for t in T),p)
            if not len(ii):continue
            R,back=np.unique(V,axis=0,return_inverse=True)
            F=finite(R,p)[back.reshape(-1)]
            assert np.all(F[:,3]>0)
            bad=mask[F@np.array([512,64,8,1])]
            J=I[ii[bad]]
            W[J,0]=p;W[J,1:6]=V[bad];W[J,6:]=F[bad]
        n=int((W[:,0]==0).sum())
        print(p,'remaining',n,round(time.time()-t,2),flush=True)
        if n<20 or p in (13,43,83):
            np.savez_compressed('level%d.npz'%H,A=A.astype(np.int16),W=W)
    print(A[W[:,0]==0][:10],flush=True)
if __name__=='__main__':runlevel(int(sys.argv[1]))
