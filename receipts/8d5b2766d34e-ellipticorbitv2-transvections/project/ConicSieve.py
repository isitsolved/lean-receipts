"""Inner matching test on the one-parameter family of points of Elliptic.py."""
from Elliptic import Q,conic,branch,tables,obstruction
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
def mod(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p if x.denominator%p else None
def sample(h):
    if h in (-3,-1,0,1,3):return
    t,a,b,d,r,s=conic(h)
    out=branch(a,b,r,s)
    if out:return out[1]
def residues(p,S):
    keep=[None]
    for h in range(p):
        if not h:
            keep.append(h);continue
        t=(h+3*pow(h,-1,p))*pow(4,-1,p)%p
        if t in (0,1,p-1) or not (t**3-8*t*t+5*t+1)%p:
            keep.append(h);continue
        # exact specialized rational lift. Disallow reduction if any
        # denominator or matching invariant may be indeterminate.
        T,A,B,D,R,Y=conic(h)
        c=T*(T-1);b=T*c
        if any(mod(x,p)==0 for x in [T-1,T-1-c,T-1-b,Y]):
            keep.append(h);continue
        m=(3*R**2+A)/(2*Y); q=3*R-m*m
        P=3*q*q-36*m*Y+4*m*m*q
        if mod(P,p)==0 or not q or mod(sample(h),p) in S:keep.append(h)
    return keep
def initials(p,b):
    q=p*p
    if b%p==0:return [a for a in range(q) if b%q==0 and a%p]
    return [a for a in range(q) if (a*a+3*b*b)*(a-b)*(a-3*b)*a%q==0]
def search(H,T):
    # t=(a²+3b²)/(4ab). For the possible additive class t=5 mod 7,
    # a²-20ab+3b² has no nontrivial zero mod 7.
    assert all((a*a-20*a+3)%7 for a in range(7))
    seed=[]
    for b in range(1225):
        seed.append([(r+25*((s-r)*2%49)) for r in initials(5,b) for s in initials(7,b)])
    length=2*H//1225+1
    full=(1<<length)-1
    data=[]
    for p,S in T.items():
        if p<17:continue
        L=residues(p,S)
        grid=[[0]*p for _ in range(p)]
        for b in range(p):
            ok={x*b%p for x in L if x!=None} if b else set(range(1,p))
            rep=sum(1<<k for k in range(0,length,p))
            # k is the bit number. Each grid cell tests a+1225*k.
            m=sum(1<<((r*pow(1225,-1,p))%p) for r in ok)
            for a in range(p):
                offset=a*pow(1225,-1,p)%p
                block=((m|(m<<p))>>offset)&((1<<p)-1)
                grid[b][a]=block*rep&full
        data.append((len(L)/(p+1),p,grid))
    data.sort()
    print('primes',[p for _,p,g in data],flush=True)
    for b in range(1,H+1):
        seeds=seed[b%1225]
        if not seeds:continue
        layers=[(p,g[b%p])for _,p,g in data]
        for r in seeds:
            a=(r+H)%1225-H
            mask=(1<<((H-a)//1225+1))-1
            for p,row in layers:
                mask&=row[a%p]
                if not mask:break
            while mask:
                bit=mask&-mask;mask-=bit
                n=a+1225*(bit.bit_length()-1)
                if gcd(n,b)!=1: continue
                yield n,b
def simple(n,b):
    if gcd(n,b)!=1:return False
    return (n*n+3*b*b)*(n-b)*(n-3*b)*n*b%1225==0
if __name__=='__main__':
    import sys
    T=tables(173,True)
    if 'check' in sys.argv:
        U={p:T[p] for p in (17,23,37,43)}
        H=760
        res=set(search(H,U))
        keep={p:residues(p,S) for p,S in U.items()}
        assert res=={(n,b) for b in range(1,H+1) for n in range(-H,H+1) if simple(n,b) and all(mod(Q(n,b),p) in L for p,L in keep.items())}
        print('brute agreement',len(res),flush=True)
    H=int(sys.argv[1])
    S=list(search(H,T))
    print('height',H,'survivors',len(S),S[:25],flush=True)
    C=Counter()
    for n,b in S:
        h=Q(n,b)
        v=sample(h)
        if v==None:C['degenerate']+=1;continue
        p=obstruction(v,T)
        if p==None:print('possible match',h,flush=True)
        C[p]+=1
    print(C)
    assert C[None]==0
