"""Two independent descriptions of the Brauer class. Place 0 denotes infinity."""
from Check import np, raw
from Chart import gram
from functools import lru_cache
from collections import Counter
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions")
@lru_cache(None)
def primes(n):
    n=abs(n)
    assert n
    t=2;f=set()
    while t*t<=n:
        if n%t==0:
            f.add(t)
            while n%t==0:n//=t
        t+=1 if t==2 else 2
    if n>1:f.add(n)
    return frozenset(f)
def bad(a,b,p):
    if not p:return a<0 and b<0
    i=j=0
    while a%p==0:i^=1;a//=p
    while b%p==0:j^=1;b//=p
    if p==2:return bool((((a-1)//2)*((b-1)//2)+i*((b*b-1)//8)+j*((a*a-1)//8))%2)
    x=pow(((-1)**(i*j)*a**j*b**i)%p,(p-1)//2,p)
    assert x in (1,p-1)
    return x!=1
def test(a,b,places):
    if not (a*b):return ()
    ls=tuple(sorted(p for p in places|{0,2,7} if bad(a,b,p)))
    assert not len(ls)%2
    return ls
def run():
    with np.load('w16.npz') as z:A=z['A'].astype(np.int64)
    R=raw(A)
    h=R[:,:3]-R[:,4:]
    # gram(h,p) includes the constant M^t M. Lift via signed residues.
    p=10**11
    D=R[:,4]
    T=(gram(h,p)+p//2)%p-p//2+(D-1)[:,None,None]*(7*np.eye(3,dtype=np.int64)-2)
    assert abs(T).max()<10**9
    Out=Counter();shape=Counter();examples={}
    for (i,j,l,w),(_,_,_,r,d),M in zip(A.tolist(),R.tolist(),T.tolist()):
        S=-(i+j+l)
        N=i**3+j**3+l**3+3*(i*i*j+j*j*l+l*l*i)-4*(i*j*j+j*l*l+l*i*i)-i*j*l
        Q=5*S*S-14*(i*i+j*j+l*l)
        U=7*w*w-Q
        V=9*N-Q*S
        assert N and U
        if Q<=0 and isqrt(-Q)**2==-Q:first=()
        else:
            assert V
            first=test(-Q,7*N*V*U,primes(Q)|primes(N)|primes(U)|primes(V))
        (a,b,c),(b1,e,f),(c1,f1,g)=M
        assert (b,c,f)==(b1,c1,f1)
        assert a*e*g+2*b*c*f-a*f*f-e*c*c-g*b*b==343*d*r*r
        second=test(b*b-a*e,-7*a*d,primes(d)|primes(r))
        assert first==second,(i,j,l,w,first,second)
        if Q==0:assert not first
        Out[first]+=1
        key='split' if not first else 'no real point' if 0 in first else 'real but nonsplit'
        shape[key]+=1
        if key not in examples or max(abs(i),abs(j),abs(l),w)<examples[key][0]:
            examples[key]=(max(abs(i),abs(j),abs(l),w),(i,j,l,w),first,Q,N,U,V)
    assert all(v%2==0 for v in Out.values())
    print(len(A),shape,examples)
    print('ramification sets',len(Out),Out.most_common(10))
    print('unmarked classes', {k:n//2 for k,n in shape.items()})
if __name__=='__main__':run()
