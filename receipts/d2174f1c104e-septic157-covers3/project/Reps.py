"""Representatives for the two inert primes, plus their cyclic marking changes."""
from Match import *
from Verify import Model
import json
def points(p):
    M=Model(p)
    assert M.d==6
    V=np.array([v for v in product(range(p),repeat=5) if any(v) and next(x for x in v if x)==1])
    F=finite(V,p)
    W={tuple(v):i for i,v in enumerate(V.tolist()) if F[i,3]}
    def affine(x):
        y=x[1:].tolist()
        s=pow(next(int(z)for z in y if z),-1,p)
        return tuple(int(t)*s%p for t in y)
    def orbit(v):
        x=np.array([0,*v])
        yield v
        for t in range(p):
            x[0]=t
            k=p**6-2;y=M.Z[0]
            z=x.copy()
            while k:
                if k%2:y=M.times(y,z)
                z=M.times(z,z)
                k//=2
            assert np.array_equal(M.times(x,y),M.Z[0])
            yield affine(y)
    owner={}
    R=[]
    for v in W:
        if v in owner:continue
        for x in orbit(v):
            assert x in W and x not in owner
            owner[x]=len(R)
        R.append(v)
    assert len(R)*(p+1)==len(W)
    T=F[[W[v] for v in R]].tolist()
    rotate=[owner[affine(np.array(v)@M.Z[[(3*i)%7 for i in range(1,6)]]%p)] for v in R]
    print(p,len(R),R[:2])
    for i,f in enumerate(T):
        if project([1,*f])==((0,2)if p==3 else (2,7)):print(i,R[i],f)
    return R,T,rotate
if __name__=='__main__':
    d={p:points(p) for p in (3,5)}
    Path('tables.json').write_text(json.dumps({p:r[1] for p,r in d.items()}))
    Path('reps.json').write_text(json.dumps(d))
