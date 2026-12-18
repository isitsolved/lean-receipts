"""Two deformations, each with seven affine mixed collision values."""
from fractions import Fraction
from itertools import product
from random import Random
import json
U=[1,2,4,3,6,7,5]
def m(a,b):return U[(U.index(a)+U.index(b))%7] if a*b else 0
def inv(a):return U[-U.index(a)%7]
def dot(a,b):
    v=0
    for x,y in zip(a,b):v^=m(x,y)
    return v
def times(A,B):return [[dot(a,b) for b in zip(*B)]for a in A]
I=[[int(i==j) for j in range(4)]for i in range(4)]
def power(A,k):
    R=I
    while k:
        if k%2:R=times(R,A)
        k//=2
        if k:A=times(A,A)
    return R
def scalar(A):return A[0][0]!=0 and A==[[m(A[0][0],x) for x in t] for t in I]
def relation(q):
    f=[];r=1
    for x in q:f.append(m(r,x^1));r=m(r,x)
    assert r==1
    return f
def step(n,q,word):
    for k in word:
        j=k-1 if k>0 else -k-1
        a,b=q[j:j+2]
        x,y=n[j:j+2]
        n[j:j+2]=[x^m(a,x^y),x] if k>0 else [y,y^m(inv(b),x^y)]
        q[j:j+2]=[b,a]
def matrix(prefix,turn,z):
    Q=[U[(z*k)%7]for k in (1,4,2,-1,-4,-2)]
    f=relation(Q);cols=[]
    for v in I:
        n=v+[m(dot(f,v),inv(f[4])),0];q=Q.copy()
        step(n,q,prefix+turn+turn+[-j for j in reversed(prefix)])
        assert Q==q and dot(f,n)==0
        cols.append([x^n[-1] for x in n[:4]])
    return list(map(list,zip(*cols)))
def gens(mode,z):
    d=[1,2,6] if mode else [0,1,3]
    crossing={}
    for i,j in product(range(3),repeat=2):
        k=Fraction(d[j],d[i]) if mode else d[j]-d[i]
        crossing.setdefault(k,[]).append((i,j+3))
    order=list(range(6));prefix=[];G=[]
    for k in sorted(crossing):
        turn=[]
        for i,j in crossing[k]:
            l=order.index(i)
            assert order[l+1]==j
            order[l:l+2]=[j,i];turn.append(l+1)
        G.append(matrix(prefix,turn,z))
        prefix.extend(turn)
    assert order==[3,4,5,0,1,2] and len(G)==7
    return G
def find(G):
    rng=Random(0)
    for k in range(3000):
        A=I;word=[]
        for j in range(10):
            i=rng.randrange(7)
            word.append(i)
            A=times(G[i],A)
        if scalar(power(A,585)) and all(not scalar(power(A,t)) for t in (195,117,45)):
            v=I[0];o=set()
            for j in range(585):
                h=inv(next(x for x in v if x))
                o.add(tuple(m(h,x)for x in v))
                v=[dot(r,v) for r in A]
            assert len(o)==585 and v[0] and not any(v[1:])
            return word,A
    raise ValueError('no Singer word')
if __name__=='__main__':
    data=[]
    for mode in (0,1):
        for z in (1,-1):
            G=gens(mode,z);w,A=find(G)
            print(mode,z,w,A,flush=True)
            data.append([G,w,A])
    print(json.dumps(data))
