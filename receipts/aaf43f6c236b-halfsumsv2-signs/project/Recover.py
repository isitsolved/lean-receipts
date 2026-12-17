"""Joint reconstruction in the local period basis. Standard Python, no floating point."""
from math import factorial,isqrt
from pathlib import Path
import json
from Height import table,coefs
N=73
assert __debug__
def plan():
    x,y,z=1,0,0
    hit=[]
    # Multiplication by the geometric root of X^3+wX+1.
    for j in range(73):
        if z==0:hit.append((-j)%73)
        x,y,z=z,x^((z<<1)^(11 if z>=4 else 0)),y
    assert (x,y,z)==(1,0,0)
    assert len(hit)==9 and len({(i-j)%73 for i in hit for j in hit if i!=j})==72
    return sorted(hit)
D=plan()
H=[pow(3,73*i,293) for i in range(4)]
assert len({pow(3,i,293)for i in range(292)})==292
cosets=[[(h*pow(3,i,293))%293 for h in H] for i in range(73)]
addr=[None]*293
for i,L in enumerate(cosets):
    for j in L:addr[j]=i
def const(a,m):return [(-a)%m]*73
def add(a,b,m):return [(x+y)%m for x,y in zip(a,b)]
def scale(a,t,m):return [x*t%m for x in a]
def trace(a,m):return -sum(a)%m
def transformed(a,m,dual=False):
    return [sum(a[(j+i if dual else j-i)%73]for i in D)*pow(2,-1,m)%m for j in range(73)]
def rawmul(a,b,m):
    # Direct convolution, also used to check the packed implementation.
    r=[0]*293
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    v=x*y
                    for h in cosets[i]:
                        for k in cosets[j]:r[(h+k)%293]+=v
    assert all(len({r[j]for j in L})==1 for L in cosets)
    return [(r[L[0]]-r[0])%m for L in cosets]
def times(a,b,m):
    # Cyclic convolution in the group algebra modulo the all-ones vector.
    n=(293*m*m).bit_length()
    def pack(v):
        return sum((v[addr[j]]%m)<<(n*j) for j in range(1,293))
    z=pack(a)*pack(b)
    mask=(1<<n)-1
    def coeff(j):return ((z>>(j*n))&mask)+((z>>((293+j)*n))&mask)
    c=coeff(0)
    return [(coeff(L[0])-c)%m for L in cosets]
def power(x,e,m):
    a=const(1,m)
    while e:
        if e%2:a=times(a,x,m)
        e//=2
        if e:x=times(x,x,m)
    return a
def poly(a,k):
    # Any lifts of the input coefficients suffice; precision is guard-banded
    # because division by j in the Newton identities may lose 3-adic digits.
    m=3**k;M=3**(k+34)
    assert factorial(73)%3**34==0 and factorial(73)%3**35
    s=[73];r=const(1,M)
    for i in range(73):
        r=times(r,a,M)
        s.append(trace(r,M))
    out=[1]
    for j in range(1,74):
        v=-sum(out[j-i]*s[i]for i in range(1,j+1))
        t=1
        while j%(3*t)==0:t*=3
        M//=t
        assert v%t==0
        out.append(v//t*pow(j//t,-1,M)%M)
    assert M==m
    return [x%m for x in out]
def evaluate(f,a,m):
    v=const(f[0],m)
    for c in f[1:]:v=add(times(v,a,m),const(c,m),m)
    return v
def lift(f,a,k,l):
    if l<=k:return [x%3**l for x in a]
    assert 1<=k<l<=2*k
    df=[(73-i)*x for i,x in enumerate(f[:-1])]
    inv=power(evaluate(df,a,3),3**73-2,3)
    r=1
    while r<l:
        r=min(k,2*r) if r<k else l
        m=3**r
        v=evaluate(df,a,m)
        inv=times(inv,add(const(2,m),scale(times(v,inv,m),-1,m),m),m)
        if r>k:a=add(a,scale(times(inv,evaluate(f,a,m),m),-1,m),m)
    assert not any(evaluate(f,a,m))
    return a
def center(c,m):
    v=c%m
    return v-m if v>m//2 else v
def recover(res,info):
    M=3**info[2]
    h=2**info[1]
    x=h*center(res*pow(h,-1,M),M)
    if abs(x)>info[0]:raise ValueError('coefficient bound')
    return x
def reconstruct(a,row):
    k,l=row['K']
    m=3**k
    if len(a)!=73 or sum(a)%m or not any(x%3 for x in a):
        raise ValueError('expected a primitive trace-zero input')
    f0=poly(a,k)
    def rebuild(f0,bounds):
        if f0[0]!=1 or f0[1]:raise ValueError('monicity or trace')
        return [1,0]+[recover(z,b)for z,b in zip(f0[2:],bounds[2:])]
    f=rebuild(f0,row['point'])
    a=lift(f,a,k,l)
    b=transformed(a,3**l)
    g=rebuild(poly(b,l),row['line'])
    if g[2]!=2*f[2]:raise ValueError('second trace')
    return f,g
def uniform(a):
    """Use the common worst-case bounds without knowing the dyadic row."""
    m=3**106
    return reconstruct([x%m for x in a],dict(K=[106,129],
        point=coefs(1755,[32,32,8,1]),line=coefs(3510,[64,4,4,1])))
def test():
    from random import Random
    rng=Random(170073)
    for k in (1,9,65,129):
        m=3**k
        a,b=[[rng.randrange(m) for _ in range(73)]for j in range(2)]
        assert times(a,b,m)==rawmul(a,b,m)
        assert trace(times(a,b,m),m)==(293*sum(x*y for x,y in zip(a,b))-4*sum(a)*sum(b))%m
        a[0]=(a[0]-sum(a))%m
        assert transformed(transformed(a,m),m,True)==scale(a,2,m)
    # A cyclic field tests arithmetic, not the desired Galois group.
    a=[4,-4]+[0]*71
    k,l=170,195
    b=transformed(a,3**l)
    A=poly(a,k)
    f=[center(u,3**k)for u in A]
    g=[center(u,3**l)for u in poly(b,l)]
    assert f[2]==-4688 and g[2]==2*f[2]
    aa=lift(f,[x%3**k for x in a],k,l)
    assert aa==[x%3**l for x in a]
    for u,h in [(a,f),(b,g)]:
        assert not any(evaluate(h,u,3**l))
    bounds=[coefs(t,[1]*73)for t in (9377,18754)]
    J=[max(v[2]for v in c)for c in bounds]
    r=dict(point=bounds[0],line=bounds[1],K=J)
    assert J[0]<J[1]<l
    assert reconstruct([z%3**J[0]for z in a],r)==(f,g)
    assert lift(f,[z%3**106 for z in a],106,129)==[z%3**129 for z in a]
    Path('example.json').write_bytes((json.dumps(dict(group='cyclic',K=J,point=f,line=g),separators=(',',':'))+'\n').encode())
    for rows in [table(False),table(True)]:
        for row in rows:
            for side in ['point','line']:
                for B,e,j in row[side][2:]:
                    for v in [B//2**e,-(B//2**e),0]:
                        assert recover(v*2**e%3**j,[B,e,j])==v*2**e
    print('cyclic arithmetic test and all centered coefficient endpoints passed',D,flush=True)
if __name__=='__main__':test()
