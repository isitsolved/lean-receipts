"""Local invariants on the 40-dimensional trace-zero space at 157."""
from itertools import product
from functools import cache
from random import Random
if not __debug__:raise SystemExit('enable assertions')
p=157
# A normal basis of F_(157^14) inside the 43rd cyclotomic field.
cosets=[tuple(pow(p,i+14*j,43)for j in range(3)) for i in range(14)]
index={x:i for i,S in enumerate(cosets)for x in S}
assert set(index)==set(range(1,43)) and pow(p,42,43)==1
# One row of the convolution for each displacement of the second orbit.
def structure(d):
    c=[0]*43
    for i in cosets[0]:
        for j in cosets[d]:c[(i+j)%43]+=1
    assert all(c[x]==c[S[0]]for S in cosets for x in S)
    return tuple((i,c[S[0]]-c[0]) for i,S in enumerate(cosets)if c[S[0]]!=c[0])
M=[structure(d) for d in range(14)]
zero=(0,)*14
one=(p-1,)*14
def rot(x):return x[-1:]+x[:-1]
def scalar(x):
    assert len(set(x))==1
    return -x[0]%p
def scale(a,t):return tuple(x*t%p for x in a)
def add(xs):return tuple(sum(u)%p for u in zip(*xs))
def mul(a,b):
    v=[0]*14
    for i,x in enumerate(a):
        if not x:continue
        for j,y in enumerate(b):
            if y:
                u=x*y
                for k,r in M[j-i]:v[(k+i)%14]+=r*u
    return tuple(n%p for n in v)
def power(x,n):
    if n==0:return one
    q=power(mul(x,x),n//2)
    return mul(x,q)if n%2 else q
# F8 = F2[t] / (t^3+t+1).
def mult(a,b):
    r=0
    while b:
        if b&1:r^=a
        a=(a<<1)^(11 if a&4 else 0)
        b>>=1
    return r
def norm(v):
    a=next(x for x in v if x)
    c=next(b for b in range(1,8)if mult(a,b)==1)
    return tuple(mult(c,x)for x in v)
plane=sorted({norm(v)for v in product(range(8),repeat=3) if any(v)})
assert len(plane)==73
neighbors=[[j for j,(a,b,c) in enumerate(plane)
            if mult(a,x)^mult(b,y)^mult(c,z)==0]for x,y,z in plane]
assert all(len(row)==9 for row in neighbors)
def act(u,d):
    return [plane.index(norm((x^mult(u,y),y,mult(d,z)))) for x,y,z in plane]
inertia=act(1,1)
rep=[min(i,k)for i,k in enumerate(inertia)]
assert len(set(rep))==41
anchor=plane.index((1,0,0))
def types():
    out=set()
    for u in range(8):
        for d in range(2,8):
            orbit=[]
            for _ in range(3):
                orbit.append((min(u,u^1),d))
                u,d=mult(u,u),mult(d,d)
            out.add(min(orbit))
    assert len(out)==8
    return sorted(out)
# Keep all such representatives. The residue labels need not be distinguishable.
TYPES=types()
def cycles(F):
    seen={anchor}
    assert rep[anchor]==anchor==F[anchor]
    for i in sorted(set(rep)):
        if i in seen:continue
        j=i
        C=[]
        while j not in seen:
            C.append(j);seen.add(j)
            j=rep[F[j]]
        assert j==i and 14%len(C)==0
        yield C
def transport(X):return [add([X[i]for i in l])for l in neighbors]
def unpack(code):
    assert 0<=code<8*p**40
    t,r=divmod(code,p**40)
    F=act(*TYPES[t])
    labels={anchor:zero}
    for C in cycles(F):
        v=[]
        for _ in C:
            r,d=divmod(r,p)
            v.append(d)
        a=tuple(v)*(14//len(v))
        for i in C:
            labels[i]=a
            a=rot(a)
    assert r==0
    x=[labels[i]for i in rep]
    x[anchor]=scale(add(x),-1)
    assert add(x)==zero and all(x[i]==x[inertia[i]]and rot(x[i])==x[F[i]] for i in range(73))
    return t,x
def pack(t,x):
    assert 0<=t<8 and len(x)==73 and all(len(v)==14 and all(0<=a<p for a in v)for v in x)
    F=act(*TYPES[t])
    digits=[a for C in cycles(F)for a in x[C[0]][:len(C)]]
    assert len(digits)==40
    n=t*p**40+sum(a*p**i for i,a in enumerate(digits))
    assert unpack(n)==(t,x)
    return n
def polynomial(X):
    # Newton identities (73 < p).
    powers=[one]*73
    tr=[0]
    f=[1]
    for j in range(1,74):
        powers=[mul(u,x)for u,x in zip(powers,X)]
        tr.append(scalar(add(powers)))
        f.append(-sum(f[j-i]*tr[i]for i in range(1,j+1))*pow(j,-1,p)%p)
    assert f[1]==0
    return f
class Oracle:
    def __init__(self,code):
        t,X=unpack(code)
        Y=[scale(a,79)for a in transport(X)]
        assert add(Y)==zero and transport(Y)==[scale(x,4)for x in X]
        self.pair=[X,Y]
        self.memo={}
        self.polys={}
    def root(self,s,t):
        if (s,t) not in self.memo:
            a,children=t
            if children:
                b=self.root(s,(a,children[:-1]))
                c=transport(self.root(1-s,children[-1]))
                v=[mul(x,y)for x,y in zip(b,c)]
            elif a==0:v=[one]*73
            elif a==1:v=self.pair[s]
            else:v=[mul(x,y)for x,y in zip(self.pair[s],self.root(s,(a-1,())))]
            self.memo[s,t]=v
        return self.memo[s,t]
    def __call__(self,label):
        tag,s,t=label
        if tag=='F':
            if s not in self.polys:self.polys[s]=polynomial(self.pair[s])
            return self.polys[s][t]
        assert tag=='T'
        return scalar(add(self.root(s,t)))
def test():
    assert 3**185<8*p**40<3**186
    rng=Random(15773)
    for _ in range(5):
        x=tuple(rng.randrange(p) for _ in range(14))
        assert mul(x,one)==x and power(x,p)==rot(x)
    for i,typ in enumerate(TYPES):
        n=i*p**40+rng.randrange(p**40)
        assert pack(*unpack(n))==n
        oracle=Oracle(n)
        assert oracle(('F',1,2))==2*oracle(('F',0,2))%p
        for s in range(2):
            X=oracle.pair[s]
            f=oracle.polys[s]
            assert f[-1]==-scalar(__import__('functools').reduce(mul,X))%p
            a=zero
            for b in f:a=add([mul(a,X[0]),scale(one,b)])
            assert a==zero
            assert oracle(('T',s,(0,())))==73
            assert oracle(('T',s,(2,((2,()),))))==oracle(('T',1-s,(2,((2,()),))))
        print(typ,sorted(map(len,cycles(act(*typ)))),oracle(('F',0,2)),oracle(('F',1,2)),flush=True)
    print('8 types, 40 residues, 186 trits. Round trips and invariant tests passed.')
if __name__=='__main__':test()
