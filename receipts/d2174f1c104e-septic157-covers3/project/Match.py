from Search import *
from Verify import U,mul
from collections import Counter
def div(f,x):
    g=[1]
    for a in f[1:]:g.append(a^mul(g[-1],x))
    assert not g.pop()
    return g
def normed(g):
    a=U[(-5*U.index(g[3]))%7]
    return (mul(g[1],a),mul(g[2],mul(a,a)))
def orb(t):
    x,y=t
    for _ in range(3):
        yield (x,y);yield (y,x)
        x,y=mul(x,x),mul(y,y)
def project(f):
    for x in range(1,8):
        if root(f,x):
            g=div(f,x)
            if not any(root(g,y)for y in range(1,8)):return normed(g)
            return
def run(p):
    V=np.array([v for v in product(range(p),repeat=5) if any(v) and next(x for x in v if x)==1])
    F=finite(V,p)
    C=Counter()
    for v,f in zip(V,F.tolist()):
        if f[-1]:
            t=project([1,*f])
            C[min(orb(t)) if t else ()]+=1
    print(p,C,'target',min(orb((0,2) if p==3 else (2,7))))
if __name__=='__main__':run(3);run(5)
