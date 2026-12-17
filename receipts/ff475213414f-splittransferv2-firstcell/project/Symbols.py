"""A fresh dual calculation for the level-157 system. Python standard library."""
from itertools import product
from math import gcd
from collections import Counter
from pathlib import Path
import json
if not __debug__:raise SystemExit('enable assertions')
p=157
inv=[0]+[pow(i,-1,p)for i in range(1,p)]
def pt(x):
    a,b,c=(v%p for v in x)
    if a:return 1,b*inv[a]%p,c*inv[a]%p
    if b:return 0,1,c*inv[b]%p
    assert c
    return 0,0,1
pts=[(0,0,1)]+[(0,1,i) for i in range(p)]+[(1,i,j) for i,j in product(range(p),repeat=2)]
# One distinguished coordinate (first), signs and the remaining transposition.
def key(a,b,c):
    def r(i):return min(i%p,(-i)%p)
    if a:
        b,c=sorted([r(b*inv[a]),r(c*inv[a])])
        return (1,b,c)
    if b*c:return (0,1,min(r(b*inv[c]),r(c*inv[b])))
    return (0,0,1)
def labels(x):
    a,b,c=x
    return key(a,b,c),key(b,c,a),key(c,a,b)
def quotient():
    keys=sorted({key(*x)for x in pts})
    raw={x:1<<i for i,x in enumerate(keys)}
    L={x:tuple(raw[k] for k in labels(x)) for x in pts}
    piv={}
    def add(r):
        while r:
            j=r.bit_length()-1
            if j not in piv:
                piv[j]=r^(1<<j)
                return
            r^=piv[j]^(1<<j)
    for (a,b,c),(r,s,t) in L.items():
        u,v,w=L[pt((a+b,b,c))]
        i,j,k=L[pt((a,a+b,c))]
        add(r^u^v^i);add(s^v^i^j);add(t^w^k)
    free=[]
    red=[]
    def evaluate(z):
        ans=0
        while z:
            i=z.bit_length()-1;ans^=red[i];z^=1<<i
        return ans
    for i,x in enumerate(keys):
        if i not in piv:
            red.append(1<<len(free));free.append(x)
        else:red.append(evaluate(piv[i]))
    assert len(free)==54
    print('signed distinguished symbols, rank, dimension',len(keys),len(piv),len(free))
    return free,{x:tuple(evaluate(y) for y in z)for x,z in L.items()}
def row(x,H):
    a,b,c=x
    return tuple(a*r+b*s+c*t for r,s,t in zip(H[:3],H[3:6],H[6:]))
def times(A,B):
    return sum((row(A[i:i+3],B) for i in (0,3,6)),())
def adj(H):
    a,b,c,d,e,f,g,h,i=H
    return (e*i-f*h,c*h-b*i,b*f-c*e,f*g-d*i,a*i-c*g,c*d-a*f,d*h-e*g,b*g-a*h,a*e-b*d)
def det(H):return sum(u*v for u,v in zip(H[:3],adj(H)[::3]))
def subdivision(H):
    # Choose the shortest centered nonzero column among all columns
    # of the adjugate, reducing each coefficient modulo |det|.
    d=abs(det(H))
    if d==1:yield H;return
    assert d>1
    candidates=[]
    for i in range(3):
        v=tuple((a+d//2)%d-d//2 for a in adj(H)[i::3])
        if any(v):candidates.append(v)
    if not candidates:
        # A nonunimodular integral matrix cannot have an integral inverse.
        raise AssertionError
    v=min(candidates,key=lambda u:(sum(t*t for t in u),u))
    z=[sum(a*b for a,b in zip(v,H[i:i+3]))for i in (0,3,6)]
    assert all(t%d==0 for t in z)
    w=tuple(t//gcd(*z)for t in z)
    for j in range(3):
        if v[j]:
            A=list(H);A[j::3]=w;A=tuple(A)
            assert 0<abs(det(A))<d
            yield from subdivision(A)
def hermite(q,i):
    # H, pivot positions of the independent rows modulo q
    if i==1:
        yield (q,0,0,0,1,0,0,0,1),(1,2)
        for u in range(q):yield (1,u,0,0,q,0,0,0,1),(0,2)
        for u,v in product(range(q),repeat=2):yield (1,0,u,0,1,v,0,0,q),(0,1)
    else:
        yield (q,0,0,0,q,0,0,0,1),(2,)
        for u in range(q):yield (q,0,0,0,1,u,0,0,q),(1,)
        for u,v in product(range(q),repeat=2):yield (1,u,v,0,q,0,0,0,q),(0,)
def apply(t,z):
    a=0
    while z:
        j=z.bit_length()-1;a^=t[j];z^=1<<j
    return a
def col(H,U):
    B=times(adj(U),H)
    return adj(B),sum((a%2)<<i for i,a in enumerate(B[::3]))
def matrix(q,i,basis,L):
    out=[0]*len(basis)
    for H,_ in hermite(q,i):
        for U in subdivision(H):
            C,t=col(H,U)
            for j,x in enumerate(basis):
                out[j]^=apply(L[pt(row(x,C))],t)
    return out
powers=[1,2,4,3,6,7,5]
def mul(a,b):return powers[(powers.index(a)+powers.index(b))%7] if a*b else 0
def checkline(systems):
    piv={}
    for A,c in systems:
        for i,col0 in enumerate(A):
            y=[col0>>j&1 for j in range(54)]
            y[i]^=c
            for j in range(54):
                if not y[j]:continue
                if j not in piv:
                    z=powers[-powers.index(y[j])]
                    piv[j]=[mul(z,a) for a in y]
                    break
                y=[u^mul(y[j],v)for u,v in zip(y,piv[j])]
        print('dual rank',len(piv),flush=True)
    assert len(piv)==53
    val=[1]*54
    for j in reversed(range(54)):
        if j in piv:
            val[j]=0
            for k in range(j+1,54):val[j]^=mul(val[k],piv[j][k])
    for A,c in systems:assert [apply(val,z)for z in A]==[mul(c,z)for z in val]
    return val
def line():
    free,L=quotient()
    phi=checkline([(matrix(3,2,free,L),2)])
    V={x:tuple(apply(phi,z)for z in y)for x,y in L.items()}
    for q,i,c in [(3,1,0),(5,1,2),(5,2,7),(7,1,5),(7,2,0),(2,1,4),(2,2,2)]:
        assert [apply(phi,z)for z in matrix(q,i,free,L)]==[mul(c,z)for z in phi]
    return V
def ramified(i,x,V):
    a=nh=nu=0
    for H,piv in hermite(p,i):
        z=tuple(x[j] if j in piv else 0 for j in range(3))
        if tuple(t%p for t in row(z,H))!=x:continue
        nh+=1
        for U in subdivision(H):
            nu+=1
            B=times(adj(U),H)
            mask=sum((t%2)<<j for j,t in enumerate(B[::3]))
            if not mask:continue
            if i==1:
                # All projective preimages of x are y=z'U, z'H=x.
                u=next(j for j in range(3) if j not in piv)
                for t in range(p):
                    r=list(z);r[u]=t
                    a^=apply(V[pt(row(r,U))],mask)
            else:
                # Rank one. The sum over all points vanishes for this
                # functional (checked below). Remove the kernel line.
                h=piv[0]
                for t in range(p+1):
                    r=[1,t] if t<p else [0,1]
                    r.insert(h,0)
                    a^=apply(V[pt(row(r,U))],mask)
    assert nh==(p+1 if i==1 else 1)
    return a,nh,nu
def main():
    V=line()
    s=[0,0,0]
    for c in V.values():
        for j in range(3):s[j]^=c[j]
    print('global sums',s)
    assert s==[0,0,0]
    x=next(x for x in pts if V[x][0])
    v=V[x][0]
    print('test symbol',x,v,flush=True)
    out=[]
    for i,c in [(1,1),(2,2)]:
        rec=ramified(i,x,V)
        print('at 157',i,rec,flush=True)
        assert rec[0]==mul(c,v)
        out.append(rec)
    test=(1,2,6)
    witness=0
    for H,_ in hermite(2,1):
        if H[8]!=2:continue
        for U in subdivision(H):
            C,t=col(H,U)
            witness^=apply(V[pt(row(test,C))],t)
    print('Iwahori test',test,witness)
    assert witness
    values=[V[x][0] for x in pts]
    data=dict(order='(0,0,1), (0,1,i), (1,i,j) lexicographic',first=values,
              symbol=x,value=v,ramified=out,iwahori=witness)
    Path('dual.json').write_bytes((json.dumps(data,separators=(',',':'))+'\n').encode())
if __name__=='__main__':main()
