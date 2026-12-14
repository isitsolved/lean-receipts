"""Direct eight-rule and decoder tests. No generated path is input to decode()."""
from itertools import product,accumulate
from random import Random
from functools import lru_cache
from decoder import sep,atoms,simulate

@lru_cache(None)
def cherries(a):
    """Return vertical slots 1..n-1 forbidden in an atom of ranks 0..n-1."""
    n=len(a)
    if n==1:return ()
    if n==2:return (1,)
    plus=[k for k in range(1,n) if max(a[:k])==k-1]
    minus=[k for k in range(1,n) if min(a[:k])==n-k]
    assert bool(plus)!=bool(minus)
    cuts=[0]+plus+minus+[n]
    z=[]
    for i,j in zip(cuts,cuts[1:]):
        b=a[i:j]; low=min(b)
        z.extend(low+k for k in cherries(tuple(x-low for x in b)))
    return tuple(sorted(z))

def atom_checks(N=8):
    count=bad=0;g=[0]
    for k in range(1,N+1):
        pool=atoms(k);g.append(len(pool))
        marked=0
        for a in pool:
            z=cherries(a);marked+=len(z)
            for s in range(1,k):
                y=[2*x-int(x>=s) for x in a]
                assert simulate(y)==(s not in z),(k,a,s,z)
                count+=1;bad+=int(s in z)
        if k>=2:assert marked==(k-1)*g[k-1]
        print(k,len(pool),marked)
    print('single internal marks',count,'blocked',bad)

def valid(a):
    return len(a)==1 or (a in sep(len(a)) and all(max(a[:j])>=j for j in range(1,len(a))))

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
            # The test generator uses sizes <=6. All possible cut lengths
            # in that alphabet are tested, including incorrect longer ones.
            for k in range(1,min(6,len(s))+1):
                q=[dist(y) for y in s[:k]]
                if min(q)<1 or len(set(q))!=k:break
                p=[0]+sorted(q)
                gaps=[b-a for a,b in zip(p,p[1:])]
                if max(gaps)>2 or gaps.count(1)>1:continue
                a=tuple(p.index(y)-1 for y in q)
                if valid(a):found.append((i,u,gaps.index(1) if 1 in gaps else -1,a))
        assert found and len(set(a[0] for a in found))==len(found)
        i,u,d,z=found[0]
        if u:hi+=2*len(z)-int(d>=0)
        else:lo-=2*len(z)-int(d>=0)
        del sides[i][:len(z)]
        r=[]
        while sides[i] and lo<=sides[i][0]<=hi:r.append(sides[i].pop(0))
        path.append((i,u,d,z,r))
    return path

def examples(N=8000):
    rng=Random(261201459)
    pool={k:atoms(k) for k in range(1,7)}
    short=internal=0
    for it in range(N):
        lo,hi=0,2
        delim=[(0,2)]*2
        sides=[[],[]]
        ban=[False,False]
        path=[]
        for j in range(1+rng.randrange(7 if it<300 else 25)):
            i,u=rng.choice([(a,b) for a,b in product([0,1],repeat=2)
                if not(path and path[-1][0]==1 and a==0 and b!=path[-1][1])])
            k=rng.choice([1,1,1,2,2,3,4,5,6])
            z=rng.choice(pool[k])
            d=rng.choice([-1]+[t for t in range(int(ban[u]),k) if t not in cherries(z)])
            ban[u]=(d==k-1)
            short+=int(d>=0);internal+=int(d>0)
            for v in z:
                step=2*(v+1)-int(0<=d<=v)
                sides[i].append(hi+step if u else lo-step)
            if u:hi+=2*k-int(d>=0)
            else:lo-=2*k-int(d>=0)
            r=[]
            if rng.randrange(3)==0:
                r=[rng.randint(*delim[i])]+[rng.randint(lo,hi) for _ in range(rng.randrange(6))]
                delim[i]=lo,hi
            sides[i].extend(r)
            path.append((i,u,d,z,r))
        w=sides[0][::-1]+[0,2]+sides[1]
        assert path==decode(w,len(sides[0]))
        if it<300:assert simulate(w)
    print('codes',N,'short',short,'internal',internal,'simulated',300)
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    atom_checks()
    examples()
