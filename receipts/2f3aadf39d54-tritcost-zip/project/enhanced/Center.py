"""Height reductions by centered incidence and exact lower-component values."""
from functools import cache
from pathlib import Path
import sys
import itertools
from math import prod,isqrt
from fractions import Fraction as Q
from collections import Counter

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'global'))
import Trees as T
from Envelope import costs

if not __debug__:raise SystemExit('enable assertions')


def network(side,t):
    nodes=[]
    edges=[]
    def visit(side,t,parent):
        i=len(nodes)
        nodes.append((side,t[0]))
        if parent is not None: edges.append((parent,i))
        for w in t[1]:visit(1-side,w,i)
    visit(side,t,None)
    return tuple(nodes),tuple(edges)


@cache
def factors(side,t):
    # Edges are in depth-first order.  A 1 endpoint pays one unit towards
    # the l^2 pair at that vertex.  Each side chooses only the deficit.
    vertices,edges=network(side,t)
    lists=[]
    for i,(_,a) in enumerate(vertices):
        indexes=[k for k,e in enumerate(edges)if i in e]
        lists.append(tuple(itertools.combinations(indexes,max(0,2-a))))
    best=None
    for choice in itertools.product(*lists):
        w=tuple(int(k in choice[i])+int(k in choice[j]) for k,(i,j) in enumerate(edges))
        score=Q(1,4)**w.count(0)*Q(576,73)**w.count(1)*8**w.count(2)
        if best is None or (score,w)<best:best=(score,w)
    assert best is not None
    return best


@cache
def components(side,t):
    # Return the linear combination of products that gives the contribution
    # of nonempty cut sets to the centered value.
    vertices,edges=network(side,t)
    n=len(vertices)
    w=factors(side,t)[1]
    out=Counter()
    for cut in range(1,1<<len(edges)):
        children=[[]for _ in range(n)]
        roots=[0]
        c=Q(1)
        for k,(i,j) in enumerate(edges):
            if cut>>k&1:
                roots.append(j)
                c*=Q(-9,73)if w[k]else Q(-1,2)
            else:children[i].append(j)
        def walk(i):
            return vertices[i][1],tuple(sorted(walk(j)for j in children[i]))
        fs=tuple(sorted(min(T.reroot(vertices[i][0],walk(i)))for i in roots))
        out[fs]+=c
    return tuple((fs,c)for fs,c in out.items()if c)


@cache
def raw_square(side,t,B):
    vertices,edges=network(side,t)
    v=1
    for i,(s,a) in enumerate(vertices):
        deg=sum(i in e for e in edges)
        d=max(0,2-a)
        v*=((s+1)*B)**a*9**min(d,deg)*73**max(0,d-deg)
    return v


def trits(H,h=1):
    m,k=h,0
    while m<=2*H:
        m*=3
        k+=1
    return k


@cache
def improved(side,t,B):
    vertices,edges=network(side,t)
    sq=factors(side,t)[0]*prod(((s+1)*B)**a for s,a in vertices)
    extra=[sum(max(0,a-2)for s,a in vertices if s==i)for i in range(2)]
    sq*=Q(72,73)**abs(extra[0]-extra[1])*Q(13,20)**(2*min(extra))
    # Strict bound |centered| < sqrt(sq). Choose an integer cost satisfying
    # (4*3^k)^2 >= 4*sq, also enough for every raw cut component.
    k=1
    while (4*3**k)**2<4*sq:k+=1
    raw=max(trits(isqrt(raw_square(s,v,B))) for fs,c in components(side,t) for s,v in fs)
    return max(k,raw),k,raw,sq


@cache
def collide(side,t,B):
    base,k,raw,sq=improved(side,t,B)
    gain=(8*3**(base-1))**2>=4*sq and raw<base
    if gain:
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
                if improved(*v,B)[0]<base:
                    return base-1,8,v
    return base,4,None


def coeff(label,B,cap):
    if B==T.B and cap==T.CAP:
        return costs(label[1],B)[label[2]]
    return T.bounds(label,B,cap)


def weight(label,B=T.B,cap=T.CAP):
    tag,s,t=label
    if tag=='F':return coeff(label,B,cap)[2]
    return collide(s,t,B)[0]


def choose(a,B=T.B,cap=T.CAP,d=9):
    assert len(a)==73 and sum(a)%3==0 and any(x%3 for x in a)
    R=T.Local([x%3 for x in a],1)
    piv={}
    selected=[]
    for label in sorted(T.labels(d),key=lambda lab:(weight(lab,B,cap),lab)):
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


def bill(a,B=T.B,cap=T.CAP,d=9):
    ks=[weight(l,B,cap) for l in choose(a,B,cap,d)]
    return sum(ks),max(ks)


def test_shapes(B=T.B):
    for d in range(4,10):
        scores=[improved(s,t,B)[:3]for s,t in T.shapes(d)]
        collisions=Counter(str(h)+(' fused' if t else '') for _,h,t in (collide(s,t,B)for s,t in T.shapes(d)))
        print(d,len(scores),min(k for k,u,v in scores),max(k for k,u,v in scores),
              max(v-u for k,u,v in scores),collisions)


def nearest(residue,modulus,center):
    # Unique representative strictly within half a period if one exists.
    center=Q(center)
    return residue+modulus*((center-residue)/modulus+Q(1,2)).__floor__()


def exact_tree(A,side,t,B,use_collisions=True):
    # Every required fragment is evaluated with the *current* vector.
    m=A.m
    k,h,fused=collide(side,t,B)if use_collisions else (improved(side,t,B)[0],4,None)
    assert A.k>=k
    sq=improved(side,t,B)[3]
    assert (h*m)**2>=4*sq
    congr=0 if fused is None else exact_tree(A,*fused,B,False)
    shift=Q(0)
    for fs,c in components(side,t):
        vals=[]
        for color,w in fs:
            r=nearest(A.value(('T',color,w)),m,0)
            bound=raw_square(color,w,B)
            assert m>2*isqrt(bound)
            if r*r>bound:raise ValueError('cut component bound')
            vals.append(r)
        shift+=c*prod(vals)
    v=A.value(('T',side,t))
    r=v+m*((congr-v)*pow(m,-1,h)%h)
    z=nearest(r,h*m,-shift)
    if (z+shift)**2>=sq:raise ValueError('centered tree bound')
    return z


def encode(a,B=T.B,cap=T.CAP):
    first=[x%3 for x in a]
    selected=choose(first,B,cap)
    digits=[weight(lab,B,cap)for lab in selected]
    A=T.Local(a,max(digits))
    return first[:-1],[(A.value(lab)%3**k)//3 for lab,k in zip(selected,digits)]


def decode(code,B=T.B,cap=T.CAP):
    from Recover import recover
    first,rest=code
    assert len(first)==len(rest)==72
    a=first+[(-sum(first))%3]
    selected=choose(a,B,cap)
    R=T.Local(a,1)
    target=[R.value(lab)+3*d for lab,d in zip(selected,rest)]
    prec=[weight(lab,B,cap) for lab in selected]
    final=T.parameters(B,cap)['K'][0]
    for i,lab in enumerate(selected):
        if lab[0]=='F':
            target[i]=recover(target[i],coeff(lab,B,cap))
            prec[i]=final
    k=1
    while k<final:
        if k in prec:
            R=T.Local(a,k)
            for i,lab in enumerate(selected):
                if prec[i]==k:
                    target[i]=exact_tree(R,lab[1],lab[2],B)
                    prec[i]=final
        l=min(2*k,final,min(prec))
        assert l>k
        m=3**k
        n=3**l
        a[-1]=(-sum(a[:-1]))%n
        A=T.Local(a,l)
        G=T.Local(a,l-k)
        delta=[y-A.value(lab) for y,lab in zip(target,selected)]
        assert all(t%m==0 for t in delta)
        jac=[G.gradient(lab)for lab in selected]
        correction=T.solve(jac,[t//m for t in delta],n//m)
        a=[(x+m*y)%n for x,y in zip(a[:-1],correction)]
        a.append((-sum(a))%n)
        k=l
    return a


def examples():
    from random import Random
    from Sectors import sectors
    rnd=Random(170073)
    samples=[[1,-1]+[0]*71]+[[rnd.randrange(3)for _ in range(72)]for _ in range(4)]
    for t in samples[1:]:
        t.append((-sum(t))%3)
    print('Base and enhanced costs')
    assert sum(k for H,v,k in costs(0))==4708
    print('Universal point cost:',sum(k for H,v,k in costs(0)))
    for t in samples+sectors():
        print(T.bill(t)[:2],bill(t),flush=True)


def control():
    a=[4,-4]+[0]*71
    B=9377
    cap=([1]*73,[1]*73)
    code=encode(a,B,cap)
    c=decode(code,B,cap)
    pars=T.parameters(B,cap)
    assert c==[x%3**pars['K'][0]for x in a]
    f,g=T.reconstruct(c,pars)
    assert f[2]==-4688 and g[2]==-9376
    print('cyclic control recovered:',bill(a,B,cap),f[2],g[2],flush=True)


if __name__=='__main__':
    test_shapes()
    examples()
    control()
