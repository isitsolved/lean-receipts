"""Independent enumeration by the third coordinate. Verify cross ratios and character sums."""
from Check import *
from Box import finite
from collections import defaultdict
def tuples(H=512):
    assert H<=1000
    roots=defaultdict(list)
    for t in range(157):roots[t*t%157].append(t)
    for w in range(1,H+1):
        if gcd(w,15)>1:continue
        for a in range((8*w+H)%15-H,H+1,15):
            for b in range((9*w+H)%15-H,H+1,15):
                f=5*(a+b)
                g=7*w*w+9*(a*a+b*b)-10*a*b
                for d in roots[(f*f-9*g)%157]:
                    e=((f+d)*pow(9,-1,157))%157
                    c=(4*w+15*((e-4*w)*pow(15,-1,157))+H)%2355-H
                    if c>H or gcd(a,b,c,w)!=1:continue
                    n=9*c*c-2*f*c+g
                    assert n%157==0
                    if not n:continue
                    while n%(157*157)==0:n//=157*157
                    if n%157==0:yield (a,b,c,w)
def fast(M,V,F):
    V,ix,back=np.unique(V,axis=0,return_index=True,return_inverse=True)
    assert np.array_equal(F,F[ix][back.reshape(-1)])
    assert np.array_equal(F[ix],finite(V,M.p))
    return len(V)
def verify_level(H,checker=fast):
    t=time.time()
    with np.load('level%d.npz'%H,allow_pickle=False) as Z:
        A=Z['A'].astype(np.int64)
        W=Z['W'].astype(np.int64)
    def code(L):return ((L+H)@((2*H+1)**np.arange(4))).flatten()
    assert np.array_equal(np.sort(code(A)),np.sort(code(np.array(list(tuples(H)),dtype=np.int64))))
    assert W.shape==(len(A),10)
    R=raw(A)
    assert np.all((W[:,0]>7)&(W[:,0]<512)&(W[:,0]!=157))
    assert np.all((W[:,6:]>=0)&(W[:,6:]<8))
    for f in np.unique(W[:,6:],axis=0).tolist():assert not any(root([1,*f],x) for x in range(8))
    print("domain and root tests",len(A),flush=True)
    for p in sorted(set(W[:,0].tolist())):
        I=W[:,0]==p
        M=Model(p)
        V=W[I,1:6]
        assert np.all((V>=0)&(V<p))
        cross(M,R[I],V)
        n=checker(M,V,W[I,6:])
        print(p,len(V),n,round(time.time()-t,1),flush=True)
    print("verified",len(A),flush=True)
if __name__=='__main__':verify_level(512,sums if '--slow' in sys.argv else fast)
