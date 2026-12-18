"""F8, row-major matrices, induced parabolic cohomology on the sphere."""
from itertools import product, permutations
from functools import reduce
from operator import xor
assert __debug__
P=[1,2,4,3,6,7,5]
M=[[P[(P.index(u)+P.index(v))%7] if u*v else 0 for v in range(8)] for u in range(8)]
def dot(x,y):return reduce(xor,(M[a][b] for a,b in zip(x,y)),0)
def add(a,b):return tuple(u^v for u,v in zip(a,b))
def sc(k,a):return tuple(M[k][v] for v in a)
def ident(n):return tuple(int(i==j) for i in range(n) for j in range(n))
def mm(a,b,n=2):return tuple(dot(a[i*n:(i+1)*n],b[j::n]) for i in range(n) for j in range(n))
def mv(a,v):return tuple(dot(a[i:i+len(v)],v) for i in range(0,len(a),len(v)))
def prod(A,n=2):return reduce(lambda x,y:mm(x,y,n),A,ident(n))
def columns(A,n):return [A[i::n] for i in range(n)]
def fromcols(L):return sum(zip(*L),())
def matpow(A,k,n):
    B=ident(n)
    for bit in bin(k)[2:]:
        B=mm(B,B,n)
        if bit=='1':B=mm(B,A,n)
    return B
def order(A,n):
    B=A;d=1
    while B!=ident(n):
        B=mm(B,A,n);d+=1;assert d<=504
    return d
def generate(gens,n=2):
    S={ident(n)};L=list(S)
    for g in L:
        for h in gens:
            k=mm(g,h,n)
            if k not in S:S.add(k);L.append(k)
    return len(S)
def tensor(g,m):
    return tuple(M[m[i*3+j]][g[r*2+s]] for i in range(3) for r in range(2) for j in range(3) for s in range(2))
def swap(i,j,e):
    return tuple((P[e%7] if r==i and s==j else P[-e%7] if r==j and s==i else int(r==s and r not in (i,j))) for r in range(3) for s in range(3))
def trySL():
    I=ident(2);J=(1,1,0,1)
    for a in P:
        x=(1,0,a,1)
        for t in product(range(8),repeat=4):
            if t==I or mm(t,t)!=I:continue
            u=prod([J,x,t]); h=mm(u,u)
            if h!=I and mm(h,u)==I:
                g=[J,x,t,h,I]
                if generate(g)==504:return g
def tryM():
    A=swap(0,1,0);B=swap(1,2,0)
    for C,D in product([swap(i,j,e) for i in range(3) for j in range(i) for e in range(7)],repeat=2):
        X=prod([C,B,A,D],3)
        if order(X,3)==3:
            m=[A,B,C,X,D]
            if generate(m,3)==294:return m
def red(L,v):
    t=[]
    for p,w in L:
        t.append(v[p]);v=add(v,sc(v[p],w))
    return v,tuple(t)
def push(L,v):
    v,_=red(L,v)
    if any(v):
        p=next(i for i,c in enumerate(v) if c)
        L.append((p,sc(P[-P.index(v[p])],v)))
        return True
def parabolic(G):
    D=[add(g,ident(6)) for g in G]
    L=[]
    for v in columns(ident(6),6):assert push(L,sum((mv(d,v) for d in D),()))
    U=[];ranks=[]
    for i,d in enumerate(D):
        basis=[]
        for w in columns(d,6):push(basis,w)
        ranks.append(len(basis))
        for _,w in basis:
            u=mv(prod(G[:i],6),w)
            z=u+(0,)*(6*i)+w+(0,)*(6*(len(D)-1-i))
            z,_=red(U,z)
            if any(z[:6]):assert push(U,z)
            else:push(L,z[6:])
    assert ranks==[3,3,3,4,2] and len(U)==6 and len(L)==9
    def coords(Z):
        rem,t=red(L,sum(Z,()))
        assert not any(rem)
        return t[6:]
    reps=[[v[i:i+6] for i in range(0,30,6)] for p,v in L[6:]]
    assert fromcols([coords(z) for z in reps])==ident(3)
    return reps,coords
def braid(G,Z,word):
    G=list(G);Z=list(Z)
    for w in word:
        i=abs(w)-1
        x,y=G[i:i+2];u,v=Z[i:i+2]
        if w>0:
            q=prod([x,y,matpow(x,5,6)],6)
            G[i:i+2]=q,x
            Z[i:i+2]=add(add(u,mv(x,v)),mv(q,u)),u
        else:
            t=matpow(y,5,6)
            G[i:i+2]=y,prod([t,x,y],6)
            Z[i:i+2]=v,mv(t,add(add(u,v),mv(x,v)))
    return G,Z
def rev(w):return [-i for i in w[::-1]]
def small(i):
    w=list(range(4,i+1,-1))
    return w+[i+1]*2+rev(w)
def box(G,reps,c,w):
    out=[]
    for z in reps:
        h,v=braid(G,z,w)
        assert h==G
        out.append(c(v))
    return fromcols(out)
if __name__=='__main__':
    g=trySL();m=tryM()
    print(g,m)
    G=list(map(tensor,g,m));print(prod(G,6))
    reps,c=parabolic(G)
    for i in range(4):
        w=small(i)
        h,v=braid(G,reps[0],w)
        d=1
        while h!=G:
            h,v=braid(h,v,w);d+=1;assert d<50
        b=box(G,reps,c,w*d)
        print(i,d,b,order(b,3))
