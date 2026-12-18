"""F8, row-major matrices, column cocycles, branch numbering 0..6."""
import itertools as it
from functools import reduce
from operator import xor
assert __debug__
P=[1,2,4,3,6,7,5]
K=range(8)
M=[[P[(P.index(u)+P.index(v))%7] if u*v else 0 for v in K] for u in K]
def dot(x,y):return reduce(xor,(M[a][b] for a,b in zip(x,y)),0)
def add(a,b):return tuple(u^v for u,v in zip(a,b))
def sc(k,a):return tuple(M[k][v] for v in a)
def mult(a,b,n=2):
    return tuple(dot(a[i*n:(i+1)*n],b[j::n]) for i in range(n) for j in range(len(b)//n))
def mv(a,v):return tuple(dot(a[i:i+len(v)],v) for i in range(0,len(a),len(v)))
def det(x):return M[x[0]][x[3]]^M[x[1]][x[2]]
def inv(x):return sc(P[-P.index(det(x))],(x[3],x[1],x[2],x[0]))
def conj(x,y):return mult(mult(x,y),inv(x))
I=(1,0,0,1);J=(1,1,0,1)
E=(1,0,0,0,1,0,0,0,1)
def mm(a,b):return mult(a,b,3)
def columns(A,n):return [A[i::n] for i in range(n)]
def fromcols(L):return sum(zip(*L),())
def prod(a):return reduce(mult,a,I)
def rankone(a):return any(a) and not det(a)
def sum2(L):return reduce(add,L,(0,0))
def generate(gens):
    S={I};L=[I]
    for g in L:
        for h in gens:
            k=mult(g,h)
            if k not in S:S.add(k);L.append(k)
    return len(S)
def braid(G,Z,i,sg):
    G=list(G);Z=list(Z);x,y=G[i:i+2];u,v=Z[i:i+2]
    if sg>0:
        q=conj(x,y)
        G[i:i+2]=q,x
        Z[i:i+2]=add(add(u,mv(x,v)),mv(q,u)),u
    else:
        G[i:i+2]=y,conj(inv(y),x)
        Z[i:i+2]=v,mv(inv(y),add(add(u,v),mv(x,v)))
    return G,Z
def apply(G,Z,word):
    for w in word:G,Z=braid(G,Z,abs(w)-1,w)
    return G,Z
def conditions(G,Z):
    assert all(not det(fromcols([v,w])) for g,v in zip(G,Z) for w in columns(add(I,g),2))
    assert not any(sum2(mv(prod(G[:i]),z) for i,z in enumerate(Z)))
def join(A):return sum(A,())
def parabolic(G):
    D=[add(g,I) for g in G]
    L=[next(w for w in columns(d,2) if any(w)) for d in D]
    K=[mv(prod(G[:i]),v) for i,v in enumerate(L)]
    i,j=next((i,j) for i in range(7) for j in range(i) if det(fromcols([K[i],K[j]])))
    U=inv(fromcols([K[i],K[j]]))
    rows={}
    def red(v):
        t=()
        for p,(w,_) in rows.items():t+=(v[p],);v=add(v,sc(v[p],w))
        return v,t
    def push(v):
        v,t=red(v)
        if any(v):
            p=next(i for i,c in enumerate(v) if c);r=P[-P.index(v[p])]
            rows[p]=(sc(r,v),p)
            return True
    for v in [(1,0),(0,1)]:assert push(join([mv(d,v) for d in D]))
    for k in range(7):
        if k not in (i,j):
            Z=[(0,0)]*7;Z[k]=L[k]
            a,b=mv(U,K[k]);Z[i]=sc(a,L[i]);Z[j]=sc(b,L[j])
            conditions(G,Z);push(join(Z))
    assert len(rows)==5
    def coords(Z):
        conditions(G,Z)
        rem,t=red(join(Z))
        assert not any(rem)
        return t[2:]
    reps=[[v[i:i+2] for i in range(0,14,2)] for v,p in list(rows.values())[2:]]
    return reps,coords
def interval(G,lo,hi):
    T=prod(G[lo:hi]);d=1;N=I;A=T
    while A!=I:N=add(N,A);A=mult(A,T);d+=1;assert d<=63
    return d,N
def loop(G,reps,coords,word,lo,hi):
    cols=[]
    for z in reps:
        g,v=apply(G,z,word)
        d,N=interval(g,lo,hi)
        s=mv(N,sum2(mv(prod(g[lo:i]),v[i]) for i in range(lo,hi)))
        for i in range(lo,hi):v[i]=add(v[i],mv(add(g[i],I),s))
        h,w=apply(g,v,[-i for i in word[::-1]])
        assert h==G
        cols.append(coords(w))
    R=fromcols(cols)
    assert mm(R,R)==E
    return R,d
def orbit(gens,x,need=True):
    seen={x:E};L=[x];stab=[];invs={}
    for v in L:
        for g in gens:
            w=mv(g,v);T=mm(g,seen[v])
            if w not in seen:seen[w]=T;L.append(w)
            elif need and len(stab)<20:
                U=seen[w]
                if U not in invs:
                    B=E
                    for bit in bin(511*504*64-1)[2:]:
                        B=mm(B,B)
                        if bit=='1':B=mm(B,U)
                    assert mm(B,U)==E
                    invs[U]=B
                A=mm(invs[U],T)
                assert mv(A,x)==x
                if A!=E and A not in stab:stab.append(A)
    return len(L),stab
def size(gens):
    out=[]
    for e in columns(E,3):
        q,gens=orbit(gens,e,len(out)<2);out.append(q)
    return out
G=[(5,1,1,6),(7,4,7,2),(4,7,4,3),(2,7,7,0),(6,4,3,0),(6,4,5,2),(1,7,0,1)]
data=[([1,-3],1,5),([-5,-5,6],2,6),([-3,2,-3],2,5)]
if __name__=='__main__':
    assert prod(G)==I and generate(G)==3528
    assert all(rankone(add(I,g)) for g in G)
    assert [det(g) for g in G]==[P[j] for j in (1,2,4,-4,-2,-1,0)]
    assert all(conj(J,G[j])==inv(G[5-j]) for j in range(6))
    assert conj(J,G[6])==G[6] and mult(J,J)==I
    print('GL2(8) order 3528. Product, ranks, determinant labels and real involution OK.')
    rep,c=parabolic(G)
    assert fromcols([c(z) for z in rep])==E
    print('basis:',rep)
    gens=[]
    for word,lo,hi in data:
        r,d=loop(G,rep,c,word,lo,hi)
        assert d==7
        # Also apply all elementary braids directly, without the norm formula.
        expanded=word+list(range(lo+1,hi))*((hi-lo)*d)+[-i for i in word[::-1]]
        for z,v in zip(rep,columns(r,3)):
            h,w=apply(G,z,expanded)
            assert h==G and c(w)==v
        print(word,lo,hi,d,r)
        gens.append(r)
    t=size(gens);print('successive orbit lower bounds:',t)
    assert t==[511,504,64]
    print('SL3(8) order',511*504*64)
