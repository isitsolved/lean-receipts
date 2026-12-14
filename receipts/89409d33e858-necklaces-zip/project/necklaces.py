"""Exact modular Fourier-minor matching. Python 3.10+.
Residues are labelled 0,...,n-1. Thus 0 stands for n in a subset of [n].
An orbit is represented by its lexicographically smallest subset of 1-sites.
"""
from functools import lru_cache
from itertools import combinations, count
from math import isqrt, comb

def rotate(n, a, t):
    return tuple(sorted((i+t)%n for i in a))

def orbit(n,a):
    return {rotate(n,a,t) for t in range(n)}

@lru_cache(None)
def root(n):
    for p in count(n+1,n):
        if all(p%d for d in range(2,isqrt(p)+1)):
            for x in range(1,p):
                if pow(x,n,p)==1 and all(pow(x,i,p)!=1 for i in range(1,n)):
                    return p,x

def determinant(rows,p):
    a = [list(v) for v in rows]
    det=1
    for j in range(len(a)):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            a[i],a[j]=a[j],a[i]
            det=-det
        det=det*a[j][j]%p
        inv=pow(a[j][j],-1,p)
        for t in range(j+1,len(a)):
            u=a[t][j]*inv%p
            a[t]=[(v-u*w)%p for v,w in zip(a[t],a[j])]
    return det

def minor(n,a,b):
    p,x=root(n)
    return determinant([[pow(x,i*j,p) for j in b] for i in a],p)

def layers(n,k):
    assert 1<=n and 0<=k<=n
    subsets=[[] for _ in range(n)]
    necklaces=[[] for _ in range(n)]
    h=comb(k,2)
    for a in combinations(range(n),k):
        subsets[sum(a)%n].append(a)
        o=orbit(n,a)
        if a==min(o):
            f=n//len(o)
            for r in range(h%f,n,f):
                necklaces[r].append(a)
    return subsets,necklaces

def match(n,subsets,necklaces):
    # Deterministic augmenting paths. No cardinality formula used.
    mates={}
    @lru_cache(None)
    def edge(b,a):
        return minor(n,a,b)!=0
    for start in subsets:
        # BFS. For a reached column remember its matched row. For a
        # reached row remember its predecessor column. No recursion.
        reached={start:None}
        todo=[start]
        prev={}
        free=None
        for b in todo:
            for a in necklaces:
                if a in prev or not edge(b,a):
                    continue
                prev[a]=b
                if a not in mates:
                    free=a
                    break
                c=mates[a]
                if c not in reached:
                    reached[c]=a
                    todo.append(c)
            if free is not None:
                break
        if free is None:
            raise ArithmeticError('no augmenting path')
        while free is not None:
            b=prev[free]
            mates[free]=b
            free=reached[b]
    if len(mates)!=len(necklaces):
        raise ArithmeticError('unmatched row')
    return {b:a for a,b in mates.items()},mates

@lru_cache(64)
def solve(n,k,r):
    a,b=layers(n,k)
    return match(n,a[r],b[r])

def encode(n,b):
    b=tuple(sorted(b))
    return solve(n,len(b),sum(b)%n)[0][b]

def decode(n,r,a):
    return solve(n,len(a),r%n)[1][min(orbit(n,a))]

def lplus(n,b):
    assert n>=2 and sum(b)%n==1
    a=encode(n,b)
    m=len(orbit(n,a))
    return m,min(orbit(m,tuple(i for i in a if i<m)))

def unplus(n,m,a):
    return decode(n,1,tuple(i+j for j in range(0,n,m) for i in a))

def foata(w):
    # Alphabet represented by integers in increasing order.
    z=[]
    for x in w:
        if z:
            low=z[-1]<=x
            y=[]
            start=0
            for i,c in enumerate(z):
                if (c<=x)==low:
                    y.append(c)
                    y.extend(z[start:i])
                    start=i+1
            z=y
        z.append(x)
    return tuple(z)

def unfoata(z):
    z=list(z)
    rev=[]
    while z:
        x=z.pop()
        rev.append(x)
        if z:
            low=z[0]<=x
            starts=[i for i,c in enumerate(z) if (c<=x)==low]
            y=[]
            for a,b in zip(starts,starts[1:]+[len(z)]):
                y.extend(z[a+1:b])
                y.append(z[a])
            z=y
    return tuple(reversed(rev))

def bits(n,b):
    # Occupied sites carry the SMALLER letter. Lex rank starts at zero.
    return tuple(int(i not in b) for i in range(n))

def sites(w):
    return tuple(i for i,x in enumerate(w) if not x)

def maj_to_flex(w):
    n=len(w)
    b=sites(foata(w))
    d=sorted(orbit(n,encode(n,b)))
    h=n//len(d)
    return bits(n,d[((sum(b)-comb(len(b),2))%n)//h])

def flex_to_maj(w):
    n=len(w)
    a=sites(w)
    d=sorted(orbit(n,a))
    f=(n//len(d))*d.index(a)
    return unfoata(bits(n,decode(n,f+comb(len(a),2),a)))

def audit(limit,exact):
    cases=objects=edges=0
    for n in range(1,limit+1):
        for k in range(n+1):
            X,Y=layers(n,k)
            for r,(x,y) in enumerate(zip(X,Y)):
                cases+=1
                objects+=len(x)
                assert len(x)==len(y)
                if n<=exact:
                    f,g=match(n,x,y)
                    assert set(f)==set(x) and set(g)==set(y)
                    for b,a in f.items():
                        assert g[a]==b and minor(n,a,b)!=0
                        assert (r-comb(k,2))%(n//len(orbit(n,a)))==0
                        if r==1:
                            m,t=lplus(n,b)
                            assert m==n or (2*m==n and k%4==2 and len(t)*2==k)
                            assert len(orbit(m,t))==m and unplus(n,m,t)==b
                        w=bits(n,b)
                        u=maj_to_flex(w)
                        assert flex_to_maj(u)==w and sum(u)==sum(w)
                        o=sorted(orbit(n,sites(u)))
                        maj=sum(i for i in range(1,n) if w[i-1]>w[i])
                        assert maj%n==o.index(sites(u))*(n//len(o))
                        edges+=1
        print(n,cases,objects,edges,flush=True)

if __name__=='__main__':
    import sys
    audit(*(map(int,sys.argv[1:]) if len(sys.argv)>1 else (18,10)))

