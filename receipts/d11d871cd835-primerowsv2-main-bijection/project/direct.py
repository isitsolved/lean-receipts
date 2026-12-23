"""One object at a time. No tables of subsets or necklaces. Python 3.10+."""
from math import gcd, lcm

def turn(a,t):
    t%=len(a)
    return a[t:]+a[:t]

def least(a):
    return min(turn(a,i) for i in range(len(a)))

def coeffs(w,p):
    a=[]
    while w:
        a.append(w[0]%p)
        w=[(y-x)%p for x,y in zip(w,w[1:])]
    return a

def values(a,p):
    a=list(a)
    w=[]
    for i in range(p):
        w.append(a[0])
        a=[(x+y)%p for x,y in zip(a,a[1:]+[0])]
    return w

def normal(w,p):
    c=coeffs(w,p)
    j=max(i for i,v in enumerate(c) if v)
    assert j>0
    t=-c[j-1]*pow(c[j],-1,p)%p
    return t,coeffs(turn(w,t),p),j

def engine(x,p,d):
    # Engine.code. A constant low digit forces zero sum, and a
    # completely constant input must be zero when p divides d.
    if d%p:
        a=(1-sum(x))*pow(p,-1,d)%d
        return [(t+a)%d for t in x]
    D=d//p
    low=[t%p for t in x]
    high=[t//p for t in x]
    if len(set(low))==1:
        assert sum(x)%d==0
        assert len(set(x))>1 or x[0]==0
        front=[0]*(p-2)
        tail=turn(least(engine(high,p,D)),low[0])
    else:
        t,c,j=normal(low,p)
        front=(c[:j-1]+c[j:])[:p-2]
        tail=turn(high,t)
    digits=values(front+[0,1],p)
    a=[s+p*t for s,t in zip(digits,tail)]
    a[0]=(1-sum(a[1:]))%d
    return a

def read_engine(z,p,d,q):
    # Returns a representative. q is the required input total.
    assert sum(z)%d==1%d
    if d%p:
        a=(q-1)*pow(p,-1,d)%d
        return [(t+a)%d for t in z]
    D=d//p
    t,c,j=normal([u%p for u in z],p)
    assert j==p-1 and c[-2:]==[0,1]
    front=c[:-2]
    tail=[x//p for x in turn(z,t)]
    if q%p:
        co=front+[0,q%p]
    elif any(front):
        h=max(i for i,v in enumerate(front) if v)
        co=front[:h]+[0]+front[h:]+[0]
    else:
        assert q%d==0
        tail[0]=(1-sum(tail[1:]))%D
        u=least(tail)
        a=next(i for i in range(p) if turn(u,i)==tail)
        high=read_engine(tail,p,D,-a)
        return [a+p*t for t in high]
    low=values(co,p)
    x=[a+p*b for a,b in zip(low,tail)]
    x[0]=(q-sum(x[1:]))%d
    return x

def bridge(w,p,d,q,chosen,inv=False):
    if inv:
        return [(x+chosen)%d for x in read_engine(w,p,d,q-p*chosen)]
    return engine([(x-chosen)%d for x in w],p,d)

def triangle(k):
    return k*(k-1)//2

def factors(n):
    p=2
    while n%p:p+=1
    return p,n//p

def period(a,n):
    return next(t for t in range(1,n+1) if spin(a,t,n)==a)

def spin(a,t,n):
    return tuple(sorted((x+t)%n for x in a))

def canon(a,n):
    return min(spin(a,t,n) for t in range(n))

def phase(a,c,n):
    return next(t for t in range(n) if spin(c,t,n)==a)

def sync(ds,m,R,vec,inv=False):
    # general unequal row necklaces: convert labels to phases, or the reverse
    p=len(ds)
    L=[1]
    for d in ds:L.append(lcm(L[-1],d))
    out=[0]*p
    if inv:
        offset=0
        for i,d in enumerate(ds):
            g=gcd(L[i],d)
            w=(vec[i]+offset)%g
            step=((w-vec[i]-offset)//g)*pow(L[i]//g,-1,d//g)%(d//g)
            offset+=step*L[i]
            out[i]=w
    for i in reversed(range(p)):
        d=ds[i]
        g=gcd(L[i],d)
        e=d//g
        u=(R//(m//L[i+1]))*pow(L[i]//g,-1,e)%e
        if inv:
            v=u+e*out[i]
            out[i]=v
        else:
            v=vec[i]
            assert v%e==u
            out[i]=v//e
        R-=v*(m//d)
    assert R%m==0
    return out

def combine(C,m,r,v,inv=False):
    p=len(C)
    ds=[period(c,m) for c in C]
    R=r-sum(triangle(len(c)) for c in C)
    if len(set(C))>1:
        if inv:
            return sync(ds,m,R,[(-x)%d for x,d in zip(v,ds)],True)
        return [(-x)%d for x,d in zip(sync(ds,m,R,v),ds)]
    d=ds[0]
    h=m//d
    u=len(C[0])
    assert R%h==0
    q=R//h
    sigma=(R-m*triangle(p)*u)%(p*m)
    chosen=sigma//(p*h) if sigma%(p*h)==0 else (q%d)//p
    if inv:
        z=[(v[i]-v[(i+1)%p]+int(i==p-1))%d for i in range(p)]
        return bridge(z,p,d,q,chosen,True)
    z=bridge(v,p,d,q,chosen)
    x=[0]
    for t in z[:-1]:
        x.append((x[-1]-t)%d)
    return x

def forward(n,B):
    if n==1:return tuple(B)
    p,m=factors(n)
    r=sum(B)%(p*m)
    X=[[] for _ in range(p)]
    for b in B:X[b//m].append(b%m)
    pivot=next((b for b in range(m) if 0<sum(b in x for x in X)<p),None)
    if pivot is not None:
        J=[j for j,x in enumerate(X) if pivot in x]
        t=-sum(J)*pow(len(J),-1,p)%p
        for j in J:X[j].remove(pivot)
        for j in J:X[(j+t)%p].append(pivot)
    C=[forward(m,sorted(x)) for x in X]
    V=[((sum(x)-triangle(len(x)))%m)//(m//period(c,m)) for x,c in zip(X,C)]
    i=min(range(p),key=lambda j:turn(C,j))
    C=turn(C,i)
    v=combine(C,m,r,turn(V,i))
    return canon(tuple(p*t+j for j,c in enumerate(C) for t in spin(c,v[j],m)),n)

def inverse(n,A,r):
    if n==1:return tuple(A)
    p,m=factors(n)
    A=tuple(A)
    def rows(a):return [tuple(x//p for x in a if x%p==j) for j in range(p)]
    Y=rows(A)
    C=[canon(y,m) for y in Y]
    i=min(range(p),key=lambda j:turn(C,j))
    C=turn(C,i)
    # send old row i to row zero, with the carry applied to rows 0,...,i-1
    Y=rows(spin(A,p-i,n))
    V=combine(C,m,r,[phase(y,c,m) for y,c in zip(Y,C)],True)
    X=[inverse(m,c,(triangle(len(c))+v*(m//period(c,m)))%m) for c,v in zip(C,V)]
    # Recover the lost cyclic row origin by the known total residue.
    # A row rotation does NOT in general change the sum by a unit.
    return restore(X,m,r)

def restore(X,m,r):
    p=len(X)
    pivot=next((b for b in range(m) if 0<sum(b in x for x in X)<p),None)
    if pivot is not None:
        J=[j for j,x in enumerate(X) if pivot in x]
        X=turn(X,sum(J)*pow(len(J),-1,p))
        J=[j for j,x in enumerate(X) if pivot in x]
        others=[m*j+x for j,row in enumerate(X) for x in row if x!=pivot]
        t=((r-sum(others)-pivot*len(J))//m)*pow(len(J),-1,p)%p
        ans=others+[m*((j+t)%p)+pivot for j in J]
    else:
        ans=[m*j+x for j,row in enumerate(X) for x in row]
    assert (sum(ans)-r)%(p*m)==0
    return tuple(sorted(ans))

def lplus(n,B):
    assert n>=2 and sum(B)%n==1
    A=forward(n,B)
    d=period(A,n)
    assert n//d in (1,2)
    return d,tuple(i for i in A if i<d)

def unplus(n,d,C):
    assert d==n or (2*d==n and len(C)%2==1)
    assert period(C,d)==d
    return inverse(n,tuple(x+t for t in range(0,n,d) for x in C),1)

def orbit_words(n,A):
    a=set(A)
    w=tuple(int(i not in a) for i in range(n))
    return sorted(set(turn(w,t) for t in range(n)))

def inv_to_flex(w):
    n=len(w)
    B=tuple(i for i,c in enumerate(w) if not c)
    words=orbit_words(n,forward(n,B))
    return words[((sum(B)-triangle(len(B)))%n)//(n//len(words))]

def flex_to_inv(w):
    n=len(w)
    A=tuple(i for i,c in enumerate(w) if not c)
    words=orbit_words(n,A)
    r=(triangle(len(A))+words.index(tuple(w))*(n//len(words)))%n
    B=set(inverse(n,A,r))
    return tuple(int(i not in B) for i in range(n))

