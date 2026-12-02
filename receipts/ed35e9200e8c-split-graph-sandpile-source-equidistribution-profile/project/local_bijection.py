"""A reversible wave-by-wave bijection for sorted recurrent split-graph sandpiles.

The input and output are sorted *deficits* (maximum stable height minus height).
The map never enumerates other configurations or ranks objects by their weight.
"""
from itertools import chain
from profile_certificate import configs, statistic, tri
from compare_burning import waves
import argparse


def dual(word):
    return tuple(1-b for b in reversed(word))


def box(values, stop, width):
    """Encode the distances below the inclusive upper endpoint as a subset."""
    m=len(values)
    if not m:
        return (0,)*max(0,width-1)
    assert width>0 and stop-width<values[0]<=values[-1]<=stop
    bits=[0]*(m+width-1)
    for i,x in enumerate(reversed(values)):
        bits[i+stop-x]=1
    return tuple(bits)


def unbox(word, stop):
    return tuple(reversed([stop-j+i for i,j in enumerate(k for k,b in enumerate(word) if b)]))


def separate(outer, inner):
    """A marked subsubset and the other chosen bits on its ordered complement."""
    assert sum(outer)==len(inner)
    marks=iter(inner)
    selected=tuple(next(marks) if x else 0 for x in outer)
    remainder=tuple(x for x,y in zip(outer,selected) if not y)
    return selected,remainder


def reunite(selected, remainder):
    """Rebuild the outer subset and the inner marking of its chosen positions."""
    assert len(selected)-sum(selected)==len(remainder)
    rest=iter(remainder)
    outer=tuple(1 if y else next(rest) for y in selected)
    return outer,tuple(y for x,y in zip(outer,selected) if x)


def unpack_A(A, u, v):
    small, large=A
    p=sum(small)+1
    assert len(small)==v-1 and len(large)==p-1+u and sum(large)==p
    U=large[p-1:]
    select=dual(large[:p-1])
    V,T=separate(small,select)
    return U,V,T


def pack_A(U,V,T):
    small,select=reunite(V,T)
    return small,dual(select)+U


def unpack_B(B, u, v):
    outer, large=B
    p=sum(outer)
    assert len(outer)==u and len(large)==v-1+p and sum(large)==v
    V=dual(large[:v-1])
    U,T=separate(outer,large[v-1:])
    return U,V,T


def pack_B(U,V,T):
    outer,select=reunite(U,T)
    return outer,dual(V)+select


def forward_edge(boundary,A,u,v):
    U,V,Tv=unpack_A(A,u,v)
    r=sum(U)
    assert r==1+sum(V) and len(boundary)==u
    return pack_B(U,V,boundary[r:]), boundary[:r]+Tv


def reverse_edge(B,boundary,u,v):
    U,V,Tu=unpack_B(B,u,v)
    r=sum(U)
    assert r==1+sum(V) and len(boundary)==v
    return boundary[:r]+Tu,pack_A(U,V,boundary[r:])


def burn_boxes(config, cti):
    c,b=config
    if tuple(sorted(c))!=c or tuple(sorted(b))!=b:
        raise ValueError("Both deficit sequences must be weakly increasing.")
    n,d=len(c),len(b)
    if any(not 0<=x<n+d for x in c) or any(not 0<=y<=n for y in b):
        raise ValueError("The input exceeds the stable height range.")
    pair=waves(c,b,cti)
    if pair is None:
        raise ValueError("The configuration is not recurrent.")
    P=Q=0
    prev_c=prev_i=-1
    rows=[]
    for p,s in zip(*pair):
        upper_c=P+Q if cti else P+Q+s
        upper_i=P+p if cti else P
        rows.append((box(c[P:P+p],upper_c,upper_c-prev_c),
                     box(b[Q:Q+s],upper_i,upper_i-prev_i)))
        prev_c,prev_i=upper_c,upper_i
        P,Q=P+p,Q+s
    return rows


def from_boxes(rows,cti):
    c,b=[],[]
    for C,I in rows:
        P,Q=len(c),len(b)
        c.extend(unbox(C,P+Q if cti else P+Q+sum(I)))
        b.extend(unbox(I,P+sum(C) if cti else P))
    return tuple(c),tuple(b)


def transform(config, inverse=False):
    """Forward CTI to ITC, or the exact inverse when inverse=True."""
    rows=burn_boxes(config,not inverse)
    if not rows:
        return config
    w=tuple(sum(C)+sum(I) for C,I in rows)
    if not inverse:
        P=dual(rows[0][1])
        edges=[]
        for i,(C,I) in enumerate(rows[1:]):
            edge,P=forward_edge(P,(dual(I),C),w[i],w[i+1])
            edges.append(edge)
        U=[edge[0] for edge in edges]+[P]
        output=[(U[0],(1,)*(w[0]-sum(U[0])))]
        for i,edge in enumerate(edges):
            C,I=separate(edge[1],U[i+1])
            output.append((C,I))
    else:
        U=[rows[0][0]]
        bridges=[]
        for C,I in rows[1:]:
            whole,chosen=reunite(C,I)
            bridges.append(whole)
            U.append(chosen)
        P=U[-1]
        noninitial=[]
        for i in reversed(range(len(bridges))):
            P,(small,large)=reverse_edge((U[i],bridges[i]),P,w[i],w[i+1])
            noninitial.append((large,dual(small)))
        output=[((1,)*sum(P),dual(P)),*reversed(noninitial)]
    return from_boxes(output,inverse)


def verify(limit):
    total=0
    for size in range(limit+1):
        for n in range(size+1):
            d=size-n
            images=set()
            for config in configs(n,d):
                st=statistic(n,d,config,True)
                if st is None:
                    continue
                other=transform(config)
                assert len(other[0])==n and len(other[1])==d
                assert statistic(n,d,other,False)==st
                assert transform(other,True)==config
                assert other not in images
                images.add(other)
            total+=len(images)
    print("Both coordinate maps, profile, level and injectivity verified on",total,
          "recurrent configurations through total size",limit,flush=True)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--max-total',type=int,default=8)
    verify(ap.parse_args().max_total)
