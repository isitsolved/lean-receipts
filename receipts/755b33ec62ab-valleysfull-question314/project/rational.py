"""Independent face-poset enumeration for the rational extension.
Python 3.10+, no third-party packages. Run without -O.
"""
from collections import Counter
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit('Run without -O')

def paths(a,b,n):
    def go(x,y,s):
        if x==b*n and y==a*n:
            yield s
        if x<b*n:
            yield from go(x+1,y,s+'U')
        if y<a*n and b*(y+1)<=a*x:
            yield from go(x,y+1,s+'D')
    yield from go(0,0,'')

def data(w):
    x=y=m=0
    v=[]
    for p in w.replace('DU','D U').split():
        u,d=p.count('U'),p.count('D')
        x+=u
        y+=d
        m+=min(u,d)
        v.append((x,y))
    return frozenset(v[:-1]),m-1

def certify(a,b,n):
    words={}; mu={}
    for w in paths(a,b,n):
        v,m=data(w)
        assert v not in words
        words[v]=w
        mu[v]=m
    degree={}
    for v in words:
        for i in range(len(v)+1):
            for t in combinations(v,i):
                r=frozenset(t)
                degree[r]=max(degree.get(r,-1),len(v))
    assert degree==mu
    f=Counter((i,len(v)) for v,i in degree.items())
    h=Counter()
    for v,w in words.items():
        i=len(v)
        assert (degree[v]==i)==('UUDD' not in w)
        if degree[v]!=i:
            continue
        if a>=b:
            s=sum((x-1,y-1) in v|{(0,0)} for x,y in v)
        else:
            s=sum((x+1,y+1) in v|{(b*n,a*n)} for x,y in v)
        h[i,i-s]+=1
    for i in range(n*min(a,b)):
        for j in range(i+1):
            assert f[i,j]==sum(comb(i-k,i-j)*h[i,k] for k in range(j+1))
            assert h[i,j]==sum((-1)**(j-k)*comb(i-k,j-k)*f[i,k] for k in range(j+1))
    return f,h

# Entries to compare with the print in Figures 16 and 17 of v1.
expected={
 (2,1,5,4): ([1,14,56,84,42],[1,10,20,10,1]),
 (2,1,6,4): ([0,4,54,180,165],[0,4,42,84,35]),
 (3,1,3,2): ([1,8,12],[1,6,5]),
 (3,1,6,4): ([0,4,90,480,680],[0,4,78,312,286])
}

if __name__=='__main__':
    for a,b in [(2,1),(3,1),(3,2),(4,3)]:
        for n in range(1,1+{(2,1):6,(3,1):6,(3,2):4,(4,3):3}[a,b]):
            f,h=certify(a,b,n)
            assert (f,h)==certify(b,a,n)
            print(a,b,n,sum(f.values()))
            for i in range(n*min(a,b)):
                row=([f[i,j] for j in range(i+1)],[h[i,j] for j in range(i+1)])
                if (a,b,n,i) in expected:
                    assert row==expected[a,b,n,i]
                print(i,'f',row[0],'h',row[1])

