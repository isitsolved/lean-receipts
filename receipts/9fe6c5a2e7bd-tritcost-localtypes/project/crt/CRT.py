"""Centered reconstruction with one oracle res(label) -> integer modulo 157.

The cyclic test simulates res by independent higher precision. It neither
constructs the level-157 oracle nor identifies the unknown target field.
"""
from functools import cache
from pathlib import Path
import sys
from math import isqrt, prod
from fractions import Fraction as Q
from collections import Counter

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'enhanced'))
import Center as C
from Center import T
from Recover import lift

if not __debug__:
    raise SystemExit('enable assertions')

P=157
ORACLE=0
while 3**ORACLE < 8*P**40:
    ORACLE+=1


def join(a,m,b,n):
    """Combine residues a mod m and b mod n for coprime m,n."""
    return a+m*((b-a)*pow(m,-1,n)%n)


def coeff(label,B=T.B,cap=T.CAP):
    H,v,_=C.coeff(label,B,cap)
    return H,v,max(1,C.trits(H,P*(1<<v)))


def exact_coeff(label,a,res,B=T.B,cap=T.CAP):
    H,v,k=coeff(label,B,cap)
    m=3**k
    x=join(a%m,m,res(label),P)
    z=C.nearest(join(x,m*P,0,1<<v),(m*P)<<v,0)
    if abs(z)>H:
        raise ValueError('coefficient bound')
    return z


@cache
def basic(side,t,B):
    sq=C.improved(side,t,B)[3]
    k=1
    while (4*P*3**k)**2<4*sq:
        k+=1
    cut=max(C.trits(isqrt(C.raw_square(s,v,B)),P)
            for fs,c in C.components(side,t) for s,v in fs)
    return max(k,cut),cut,sq


@cache
def collide(side,t,B):
    base,cut,sq=basic(side,t,B)
    if base>1 and cut<base and (8*P*3**(base-1))**2>=4*sq:
        for color,(a,nodes) in T.reroot(side,t):
            for u,n in Counter(nodes).items():
                if n<2:continue
                if a+len(nodes)==3:
                    return base-1,8,None
                b,forest=u
                alt=list(nodes)
                alt.remove(u)
                alt.remove(u)
                alt.append((2*b,tuple(sorted(forest*2))))
                v=min(T.reroot(color,(a,tuple(sorted(alt)))))
                if basic(*v,B)[0]<base:
                    return base-1,8,v
    return base,4,None


def weight(label,B=T.B,cap=T.CAP):
    tag,s,t=label
    if tag=='F':return coeff(label,B,cap)[2]
    return collide(s,t,B)[0]


def choose(a,B=T.B,cap=T.CAP):
    """Use exactly the raw gradients from Trees, sorted by new CRT costs."""
    assert len(a)==73 and sum(a)%3==0 and any(x%3 for x in a)
    R=T.Local([x%3 for x in a],1)
    piv={}
    selected=[]
    for label in sorted(T.labels(9),key=lambda lab:(weight(lab,B,cap),lab)):
        v=R.gradient(label)
        for i,h in piv.items():
            if v[i]:
                z=v[i]
                v=[(x-z*y)%3 for x,y in zip(v,h)]
        if not any(v):continue
        i=next(i for i,x in enumerate(v)if x)
        piv[i]=[(x*v[i])%3 for x in v]
        selected.append(label)
        if len(piv)==72:break
    assert len(piv)==72
    return selected


def bill(a,B=T.B,cap=T.CAP):
    """Return trits before oracle charge and maximum row precision."""
    ks=[weight(l,B,cap) for l in choose(a,B,cap)]
    return sum(ks),max(ks)


def side_costs(side,B=T.B,cap=T.CAP):
    ks=[weight(('F',side,j),B,cap) for j in range(2,74)]
    return sum(ks),max(ks)


def exact_tree(A,side,t,res,B=T.B,use_collisions=True):
    label=('T',side,t)
    m=A.m
    k,h,fused=collide(side,t,B)if use_collisions else (basic(side,t,B)[0],4,None)
    assert A.k>=k
    sq=basic(side,t,B)[2]
    assert (h*P*m)**2>=4*sq
    congr=0 if fused is None else exact_tree(A,*fused,res,B,False)
    shift=Q(0)
    for fs,c in C.components(side,t):
        vals=[]
        for color,w in fs:
            frag=('T',color,w)
            v=join(A.value(frag),m,res(frag),P)
            r=C.nearest(v,m*P,0)
            bound=C.raw_square(color,w,B)
            assert m*P>2*isqrt(bound)
            if r*r>bound:raise ValueError('cut component bound')
            vals.append(r)
        shift+=c*prod(vals)
    v=join(A.value(label),m,res(label),P)
    r=join(v,m*P,congr,h)
    z=C.nearest(r,h*m*P,-shift)
    if (z+shift)**2>=sq:raise ValueError('centered tree bound')
    return z


def encode(a,B=T.B,cap=T.CAP):
    first=[x%3 for x in a]
    selected=choose(first,B,cap)
    digits=[weight(lab,B,cap)for lab in selected]
    A=T.Local(a,max(digits))
    return first[:-1],[(A.value(lab)%3**k)//3 for lab,k in zip(selected,digits)]


def decode(code,res,B=T.B,cap=T.CAP):
    """Return the point root at the CRT precision for its coefficients."""
    first,rest=code
    assert len(first)==len(rest)==72
    a=list(first)+[(-sum(first))%3]
    selected=choose(a,B,cap)
    R=T.Local(a,1)
    target=[R.value(lab)+3*d for lab,d in zip(selected,rest)]
    prec=[weight(lab,B,cap) for lab in selected]
    final=side_costs(0,B,cap)[1]
    assert max(prec)<=final
    for i,lab in enumerate(selected):
        if lab[0]=='F':
            target[i]=exact_coeff(lab,target[i],res,B,cap)
            prec[i]=final
    k=1
    while k<final:
        if k in prec:
            R=T.Local(a,k)
            for i,lab in enumerate(selected):
                if prec[i]==k:
                    target[i]=exact_tree(R,lab[1],lab[2],res,B)
                    prec[i]=final
        l=min(2*k,final,min(prec))
        assert l>k
        m=3**k
        n=3**l
        a[-1]=(-sum(a[:-1]))%n
        A=T.Local(a,l)
        G=T.Local(a,l-k)
        delta=[y-A.value(lab) for y,lab in zip(target,selected)]
        if any(t%m for t in delta):raise ValueError('incompatible target')
        jac=[G.gradient(lab)for lab in selected]
        correction=T.solve(jac,[t//m for t in delta],n//m)
        a=[(x+m*y)%n for x,y in zip(a[:-1],correction)]
        a.append((-sum(a))%n)
        k=l
    return a


def reconstruct(a,res,B=T.B,cap=T.CAP):
    k,l=[side_costs(i,B,cap)[1]for i in range(2)]
    def recover_poly(side,z,r):
        f=T.poly(z,r)
        if f[:2]!=[1,0]:raise ValueError('monicity or trace')
        return [1,0]+[exact_coeff(('F',side,j),f[j],res,B,cap)for j in range(2,74)]
    f=recover_poly(0,a,k)
    z=lift(f,a,k,l)
    g=recover_poly(1,T.transformed(z,3**l),l)
    if g[2]!=2*f[2]:raise ValueError('second coefficient')
    return f,g

def examples():
    from random import Random
    from Sectors import sectors
    rnd=Random(170073)
    samples=[[1,-1]+[0]*71]+[[rnd.randrange(3)for _ in range(72)]for _ in range(4)]
    for t in samples[1:]:
        t.append((-sum(t))%3)
    print('oracle',ORACLE)
    print('point fallback, max row, with oracle',*side_costs(0),side_costs(0)[0]+ORACLE)
    print('line sum, max row',*side_costs(1))
    print('collisions',Counter('basic' if h==4 else 'fused' if u else 'zero'
          for h,u in (collide(s,t,T.B)[1:] for d in range(4,10)for s,t in T.shapes(d))))
    for i,t in enumerate(samples+sectors()):
        n,k=bill(t)
        print('sample',i,'trits, max, with oracle',n,k,n+ORACLE,flush=True)


def control():
    # Simulate the oracle by high precision only on the cyclic period example.
    a=[4,-4]+[0]*71
    B=9377
    cap=([1]*73,[1]*73)
    trees=T.Local(a,62)
    poly=T.Local(a,210)
    @cache
    def high(label):
        tag,s,t=label
        R,bound=(poly,C.coeff(label,B,cap)[0])if tag=='F' else (trees,isqrt(C.raw_square(s,t,B)))
        assert R.m>2*bound
        z=C.nearest(R.value(label),R.m,0)
        assert abs(z)<=bound
        return z

    def res(label):
        return high(label)%P

    views={k:T.Local(a,k)for k in range(1,62)}
    count=0
    for d in range(4,10):
        for s,t in T.shapes(d):
            k=collide(s,t,B)[0]
            assert exact_tree(views[k],s,t,res,B)==high(('T',s,t))
            count+=1
    assert count==240
    print('cyclic tree checks',count,flush=True)
    code=encode(a,B,cap)
    c=decode(code,res,B,cap)
    k,l=[side_costs(i,B,cap)[1]for i in range(2)]
    assert c==[x%3**k for x in a]
    f,g=reconstruct(c,res,B,cap)
    for i,h in enumerate([f,g]):
        assert h==[high(('F',i,j)) for j in range(74)]
    assert f[2]==-4688 and g[2]==-9376
    print('cyclic control, trits, max, k, l, f2, g2',*bill(a,B,cap),k,l,f[2],g[2],flush=True)


if __name__=='__main__':
    examples()
    control()
