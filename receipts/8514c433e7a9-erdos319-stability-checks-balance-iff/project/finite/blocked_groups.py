"""Disjoint prime blocks supply local sign choices before the exact half-sum enumeration."""
from itertools import product
from math import lcm,prod,log
from cores import prime

def pivots(ds):
    dmax=max(ds)
    L=lcm(*ds)
    blocks=[]
    occupied=set()
    for p in reversed(range(2,dmax+1)):
        if not prime(p) or L%p:continue
        pe=p
        while L%(pe*p)==0:pe*=p
        qa=p
        while qa<=pe:
            pos=[i for i,k in enumerate(ds) if k%qa==0]
            if len(pos)<=12 and not occupied.intersection(pos):
                blocks.append((qa,pe//qa*p,pos))
                occupied.update(pos)
                break
            qa*=p
    return blocks,occupied

def groups(ds):
    L=lcm(*ds)
    blocks,occupied=pivots(ds)
    H=prod(h for _,h,_ in blocks)
    out=[]
    for qa,h,pos in blocks:
        vs=[L//ds[i] for i in pos]
        choices=[]
        for signs in product((-1,0,1),repeat=len(pos)):
            v=sum(x*y for x,y in zip(vs,signs))
            if v%h==0:
                assert v%H==0
                choices.append((v//H,sum(1<<j for j,s in enumerate(signs) if s)))
        out.append((pos,choices))
    for i,k in enumerate(ds):
        if i not in occupied:
            w=L//k//H
            assert k*H*w==L
            out.append(([i],[(-w,1),(0,0),(w,1)]))
    return out

if __name__=='__main__':
    from cores import split
    for n in [51,54,60,65,70,80,90,100]:
        ds=max(split(list(range(1,n+1)),9),key=len)
        gs=groups(ds)
        q=sorted(gs,key=lambda g:-len(g[1]));ab=[[],[]];sizes=[1,1]
        for g in q:
            j=0 if sizes[0]<=sizes[1] else 1;ab[j].append(g);sizes[j]*=len(g[1])
        print(n,len(ds),[sum(len(p) for p,_ in side) for side in ab],sizes,flush=True)
