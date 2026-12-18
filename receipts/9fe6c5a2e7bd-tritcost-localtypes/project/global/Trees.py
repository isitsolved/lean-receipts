"""Variable-precision incidence trees for the point/line pair, Python 3."""
from functools import cache
from pathlib import Path
import sys
from collections import Counter

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from Recover import coefs, transformed, times, add, scale, const, trace, poly, reconstruct

if not __debug__:
    raise SystemExit('enable assertions')
N = 73
B = 1315
CAP = ([32,32,8,1],[64,4,4,1])

# A rooted vertex consists of a local multiplicity and sorted rooted children.
# A branch has one further, parent edge. Every internal valence is at least 3.
@cache
def rooted(d, parent=True):
    def forests(n, lower=()):
        if not n:
            yield ()
        for i in range(2,n+1):
            if i>=d: continue
            for t in rooted(i):
                if t>=lower:
                    for rem in forests(n-i,t):
                        yield (t,)+rem
    return tuple((a,nodes) for a in range(d+1)
                 for nodes in forests(d-a) if a+len(nodes)+parent >= 3)


def reroot(side, tree, parent=None):
    a,children = tree
    yield side,(a,tuple(sorted(children+((parent,) if parent else ()))))
    for i,t in enumerate(children):
        rest=children[:i]+children[i+1:]+((parent,) if parent else ())
        yield from reroot(1-side,t,(a,tuple(sorted(rest))))


@cache
def shapes(d):
    return tuple(sorted({min(reroot(side,t)) for t in rooted(d,False) if t[1]
                         for side in range(2)}))


def tree_label(side,tree):
    return ('T',side,tree)


def bounds(label,b=B,cap=CAP):
    tag,side,t=label
    if tag=='F':
        return list_coefs(b*(side+1),tuple(cap[side]))[t]
    vertices=list(reroot(side,t))
    d=sum(a for s,(a,_) in vertices)
    line=sum(a for s,(a,_) in vertices if s)
    assert d>=4
    from math import isqrt
    bound=isqrt(b**d*2**line*81**(len(vertices)-1))
    v=2   # trace of a product of at least two radical elements
    k=1
    while 3**k*2**v<=2*bound:k+=1
    return bound,v,k

@cache
def list_coefs(b,E):
    return coefs(b,E)


def labels(limit):
    for j in range(2,74):
        for side in range(2):
            yield ('F',side,j)
    for d in range(4,limit+1):
        for side,t in shapes(d):
            yield tree_label(side,t)


class Local:
    def __init__(self,a,k):
        self.k=k
        self.m=m=3**k
        self.pair=[a,transformed(a,m)]
        self.cache={}
        self.polys={}

    def coeff(self,side,j):
        if side not in self.polys:
            self.polys[side]=poly(self.pair[side],self.k)
        return self.polys[side][j]

    def transfer(self,a,in_side):
        return scale(transformed(a,self.m,in_side),2,self.m)

    def rooted(self,side,t):
        key=side,t
        if key not in self.cache:
            a,nodes=t
            if nodes:
                last=nodes[-1]
                v=self.transfer(self.rooted(1-side,last),1-side)
                rest=(a,nodes[:-1])
            elif a:
                v=self.pair[side]
                rest=(a-1,())
            else:
                return const(1,self.m)
            if rest!=(0,()):
                v=times(self.rooted(side,rest),v,self.m)
            self.cache[key]=v
        return self.cache[key]

    def value(self,label):
        tag,side,t=label
        if tag=='F':return self.coeff(side,t)
        return trace(self.rooted(side,t),self.m)

    def gradient(self,label):
        m=self.m
        tag,side,t=label
        if tag=='F':
            v=const(0,m)
            for i in range(t):
                v=add(v,scale(self.rooted(side,(t-1-i,())), -self.coeff(side,i),m),m)
            if side:v=transformed(v,m,True)
        else:
            v=const(0,m)
            for s,(a,nodes) in reroot(side,t):
                if not a%m:continue
                h=self.rooted(s,(a-1,nodes))
                if s:h=transformed(h,m,True)
                v=add(v,scale(h,a,m),m)
        return [(293*(x-v[-1]))%m for x in v[:-1]]


def choose(a,limit=9,b=B,cap=CAP):
    assert len(a)==73 and sum(a)%3==0 and any(x%3 for x in a)
    R=Local([i%3 for i in a],1)
    piv={}
    selected=[]
    for label in sorted(labels(limit),key=lambda lab:(bounds(lab,b,cap)[2],lab)):
        v=R.gradient(label)
        for i,h in piv.items():
            if v[i]:
                z=v[i]
                v=[(x-z*y)%3 for x,y in zip(v,h)]
        if not any(v):continue
        i=next(i for i,x in enumerate(v) if x)
        piv[i]=[(x*v[i])%3 for x in v]
        selected.append(label)
        if len(piv)==72:break
    assert len(piv)==72
    return selected


def bill(a,limit=9,b=B,cap=CAP):
    f=choose(a,limit,b,cap)
    ks=[bounds(lab,b,cap)[2] for lab in f]
    return sum(ks),max(ks),Counter(ks)

def solve(A,r,m):
    """Solve a system nonsingular modulo 3 over Z/m where m is a power of 3."""
    n=len(r)
    z=[[(u%m)for u in row]+[v%m] for row,v in zip(A,r)]
    for i in range(n):
        j=next(j for j in range(i,n) if z[j][i]%3)
        z[i],z[j]=z[j],z[i]
        t=pow(z[i][i],-1,m)
        pivot=z[i]=[(x*t)%m for x in z[i]]
        for j in range(n):
            if j!=i and z[j][i]:
                q=z[j][i]
                z[j]=[(x-q*y)%m for x,y in zip(z[j],pivot)]
    return [row[-1] for row in z]


def encode(a,limit=9,b=B,cap=CAP):
    first=[x%3 for x in a]
    selected=choose(first,limit,b,cap)
    digits=[bounds(lab,b,cap)[2] for lab in selected]
    A=Local(a,max(digits))
    # The first digit of every selected invariant follows from first.
    return first[:-1],[(A.value(lab)%3**k)//3 for lab,k in zip(selected,digits)]


def decode(code,limit=9,b=B,cap=CAP):
    from Recover import recover
    first,rest=code
    assert len(first)==len(rest)==72
    a=first+[(-sum(first))%3]
    selected=choose(a,limit,b,cap)
    A=Local(a,1)
    target=[recover(A.value(lab)+3*d,bounds(lab,b,cap)) for lab,d in zip(selected,rest)]
    k=1
    final=max(t[2] for t in list_coefs(b,tuple(cap[0])))
    # Only the point precision is needed. The ordinary reconstruction lifts
    # the root of the recovered polynomial for the final line coefficients.
    while k<final:
        l=min(2*k,final)
        M=3**k
        N=3**l
        a[-1]=(-sum(a[:-1]))%N
        A=Local(a,l)
        G=Local(a,l-k)
        delta=[y-A.value(lab) for y,lab in zip(target,selected)]
        assert all(t%M==0 for t in delta)
        jac=[G.gradient(lab)for lab in selected]
        correction=solve(jac,[t//M for t in delta],N//M)
        a=[(x+M*y)%N for x,y in zip(a[:-1],correction)]
        a.append((-sum(a))%N)
        k=l
    return a


def parameters(b=B,cap=CAP):
    t=[list_coefs(b*(i+1),tuple(E))for i,E in enumerate(cap)]
    return dict(point=t[0],line=t[1],K=[max(h[2]for h in d)for d in t])


def check_gradients(a,limit=9):
    from random import Random
    selected=choose(a,limit)
    rnd=Random(73157)
    for k in (1,3):
        m=3**k
        v=[rnd.randrange(m) for _ in range(72)]
        R=Local(a,k)
        S=Local(a,2*k)
        T=Local([(x+m*d)%(m*m)for x,d in zip(a,v+[-sum(v)])],2*k)
        for label in selected:
            g=R.gradient(label)
            assert (T.value(label)-S.value(label)-m*sum(x*y for x,y in zip(v,g)))%(m*m)==0


def examples():
    from random import Random
    rnd=Random(170073)
    a=[1,-1]+[0]*71
    samples=[a]+[[rnd.randrange(3)for _ in range(72)]for _ in range(4)]
    for t in samples[1:]:
        t.append((-sum(t))%3)
    print('costs for paired coefficients alone and with incidence trees')
    for t in samples:
        print([bill(t,d)[:2]for d in (0,8,9)],flush=True)
    check_gradients(samples[1])
    print('finite-difference checks passed',flush=True)
    # The control lives in the real cyclic period field, not the PSL example.
    a=[4,-4]+[0]*71
    b=9377
    cap=([1]*73,[1]*73)
    code=encode(a,b=b,cap=cap)
    c=decode(code,b=b,cap=cap)
    pars=parameters(b,cap)
    assert c==[x%3**pars['K'][0]for x in a]
    f,g=reconstruct(c,pars)
    assert f[2]==-4688 and g[2]==-9376
    print('cyclic control recovered:',bill(a,9,b,cap)[:2],f[2],g[2],flush=True)


if __name__=='__main__':
    examples()
