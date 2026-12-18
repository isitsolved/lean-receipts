"""Invariant norm form in five variables over Z. No numerical approximations."""
import itertools,json
from collections import Counter,defaultdict
from functools import lru_cache
def permutations():
    d=Counter()
    for p in itertools.permutations(range(7)):
        k=[0]*7
        for i,j in enumerate(p):k[(j-i)%7]+=1
        d[tuple(k)]+=(-1)**sum(x>y for i,x in enumerate(p)for y in p[i+1:])
    assert len(d)==246
    return d

# Packed as T^t times X1^a..X4^d times zeta^r, with stride 8 for monomials,
# 32 for T, 7 for powers of zeta subject to zeta^7=1.
def mul(a,b):
    o=defaultdict(int)
    for k,x in a.items():
        w=k%7
        for l,y in b.items():
            o[k+l-(7 if w+l%7>=7 else 0)]+=x*y
    return {i:x for i,x in o.items()if x}

def lin(i):
    f=Counter()
    for h,m in enumerate([1,2,3,6]):
        j=i*m
        for t,r,v in [(1,j,1),(1,2*j,-1),(0,2*j,-1),(0,4*j,1)]:
            f[(8**h*32+t)*7+r%7]+=v
    return dict(f)

def bound(j):
    k=pow(j,-1,7)
    return mul({(5*k)%7:1,(3*k)%7:-1},{7:1,3*k%7:-1,5*k%7:-1})

@lru_cache(None)
def parts(v):
    if not any(v):return {0:1}
    i=next(i for i,e in enumerate(v)if e)
    w=list(v);w[i]-=1
    return mul(parts(tuple(w)),lin(i+1))

@lru_cache(None)
def lambdas(j,m):
    r={0:1}
    for _ in range(m):r=mul(r,bound(j))
    return r
def unpack(n):
    v=[n//8**i%8 for i in range(4)]
    return (7-sum(v),*v)

def build():
    A=defaultdict(int)
    for k,c in permutations().items():
        def v(i,j):
            r=i*j%7
            return r-7*(r>=3)
        f={0:1}
        for j in range(1,7):
            t=sum(q*v(i,j)for i,q in enumerate(k))
            assert t%7==0
            f=mul(f,lambdas(j,4+t//7))
        for z,s in mul(parts(k[1:]),f).items():A[z]+=c*s
    print('expanded',len(A),flush=True)
    data=[]
    for mon in range(4096):
        w=unpack(mon)
        if w[0]<0:continue
        row=[]
        for t in range(25):
            d=[A.get((32*mon+t)*7+i,0)for i in range(7)]
            assert len(set(d[1:]))==1
            row.append(d[0]-d[1])
        values=[]
        for j in range(8,-1,-1):
            # triangular reduction P=T^3-3T-1, Q=T^2+T
            c=row[16+j]
            values.append(c)
            f={0:1}
            for h in range(8):
                f=mul(f,{21:1,7:-3,0:-1} if h<j else {14:1,7:1})
            for pos,x in f.items():row[pos//7]-=x*c
        assert not any(row),row
        if any(values):data.append([list(w),values[::-1]])
    print('nonzero terms',len(data),'height',max(abs(j)for _,v in data for j in v),flush=True)
    return data

if __name__=='__main__':
    with open('octic.json','w')as fp:json.dump(build(),fp,separators=(',',':'))
