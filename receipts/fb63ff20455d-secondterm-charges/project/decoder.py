"""Deterministic stress test of the two-sided code in Sections 5 and 6."""
from random import Random
from itertools import product
from functools import lru_cache

@lru_cache(None)
def sep(n):
    if n==1:return {(0,)}
    P=set()
    for i in range(1,n):
        for a,b in product(sep(i),sep(n-i)):
            P.add(a+tuple(x+i for x in b))
            P.add(tuple(x+n-i for x in a)+b)
    return P
def atoms(n):
    return sorted(a for a in sep(n) if all(max(a[:j])>=j for j in range(1,n)))
codes=[None]+[atoms(i) for i in range(1,7)]
def decode(w,bottom):
    sides=[w[:bottom][::-1],w[bottom+2:]]
    lo,hi=0,2
    path=[]
    while any(sides):
        found=[]
        for i,s in enumerate(sides):
            if not s:continue
            u=int(s[0]>hi)
            def dist(y):return y-hi if u else lo-y
            d=1+(dist(s[0])-1)%2
            for k in range(1,min(6,len(s))+1):
                q=tuple(dist(y)-d for y in s[:k])
                if any(x<0 or x%2 for x in q):break
                z=tuple(x//2 for x in q)
                if z in codes[k]:found.append((i,u,d,z))
        assert found and len(set(a[0] for a in found))==len(found)
        i,u,d,z=found[0]
        if u:hi+=2*len(z)+d-2
        else:lo-=2*len(z)+d-2
        del sides[i][:len(z)]
        r=[]
        while sides[i] and lo<=sides[i][0]<=hi:r.append(sides[i].pop(0))
        path.append((i,u,d,z,r))
    return path

def simulate(w):
    # Occupied columns at steps of two. Check the original eight pairs.
    h=max(w)-min(w)+1
    m=2*len(w)-1
    f=h+2
    mask=((1<<h)-1)*((1<<(f*m))-1)//((1<<f)-1)
    a=sum(1<<(2*i*f+y-min(w)) for i,y in enumerate(w))
    while a!=mask:
        u,v,l,r=a<<f,a>>f,a<<1,a>>1
        b=a|(mask&((u&v)|(l&r)|((u|v)&(l|r))|((u<<1)&(v>>1))|((u>>1)&(v<<1))))
        if b==a:return False
        a=b
    return True

def check(N=5000):
    rng=Random(17041)
    for it in range(N):
        lo,hi=0,2
        delim=[(0,2)]*2
        sides=[[],[]]
        allowed=[True,True]
        path=[]
        for j in range(1+rng.randrange(6 if it<200 else 30)):
            i,u=rng.choice([(a,b) for a,b in product([0,1],repeat=2)
                if not(path and path[-1][0]==1 and a==0 and b!=path[-1][1])])
            d=rng.choice([1,2]) if allowed[u] else 2
            allowed[u]=d!=1
            k=rng.choice([1,1,1,2,2,3,4,5,6])
            z=rng.choice(codes[k])
            sides[i].extend((hi+d+2*v if u else lo-d-2*v) for v in z)
            if u:hi+=d+2*k-2
            else:lo-=d+2*k-2
            r=[]
            if rng.randrange(3)==0:
                r=[rng.randint(*delim[i])]+[rng.randint(lo,hi) for _ in range(rng.randrange(7))]
                delim[i]=lo,hi
            sides[i].extend(r)
            path.append((i,u,d,z,r))
        w=sides[0][::-1]+[0,2]+sides[1]
        assert path==decode(w,len(sides[0]))
        if it<200:assert simulate(w)
    print(N,'decoded and 200 simulated')
if __name__=='__main__':check()
