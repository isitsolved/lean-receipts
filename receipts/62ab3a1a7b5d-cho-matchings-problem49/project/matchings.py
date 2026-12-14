"""Cho, Problem 4.9. Explicit matching bijections, Python 3.10+.
A history is in chronological order. None is up. Down stores (rank,a,c).
The stored rank is the actual rank from the right, independent of decoration.
"""
from functools import lru_cache
from collections import Counter
import sys
memo = lru_cache(maxsize=40000)

@memo
def data(p):
    h=a=c=w=m=0
    for step in p:
        if step is None:
            h+=1
            w+=2*c
        else:
            r,u,v=step
            h-=1
            assert 0<=r<=h
            w+=r+u*h
            a+=u
            c+=v
            m+=1
    return h,m,a,c,w

def dual_path(p):
    h=0
    out=[]
    for step in p:
        if step is None:
            out.append(None)
            h+=1
        else:
            h-=1
            r,a,c=step
            out.append((h-r,1-a,1-c))
    return tuple(out)

def pull(p,z,i):
    # X slot to (two tiles, taller history)
    y=p[:-1]
    if p[-1] is None:
        t,u,v=pull(y,z,i)
        r,a=t
        return u,(r+2*(1-a),a),v+(None,)
    r,a,b=p[-1]
    t=(r,a)
    h,_,_,c,_=data(y)
    if z and not b:
        if i<2: return t,(h-1+i,1),y+(None,)
        i-=2
    if not z and b and i>=2*c:
        return t,(i-2*c,0),y+(None,)
    u,l,v=pull(y,z,i)
    return t,u,v+(l+(b,),)

def push(t,u,v):
    # Reverse pull.
    y=v[:-1]
    if v[-1] is None:
        r,a=u
        h,_,_,c,_=data(y)
        j=h-r if a else r
        if j<2:
            return y+(t+(1-a,),),a,1-j if a else 2*c+j
        p,z,i=push((r-2*(1-a),a),t,y)
        return p+(None,),z,i
    r,a,b=v[-1]
    p,z,i=push(u,(r,a),y)
    return p+(t+(b,),),z,i+2*z*(1-b)

def extent(p,z):
    _,m,_,c,_=data(p)
    return 2*(m-c if z else c)

@memo
def bridge(x,z,reverse=False):
    # The two kinds of rows are identified by the final step of x.
    k=data(x)[0]
    assert k>0
    if x[-1] is None:
        p=x[:-1]
        i=0 if reverse else extent(p,z)
        up=True
    else:
        p=x[:-1]
        r,a,b=x[-1]
        if b==z: return x,z
        i=k if reverse else 0
        up=False
    seen=set()
    while True:
        state=(up,p,z,i,None if up else (r,a))
        assert state not in seen
        seen.add(state)
        if up:
            if i==(extent(p,z) if reverse else 0): return p+(None,),z
            j=i if reverse else i-1
            t,u,v=pull(p,z,j)
            assert push(t,u,v)==(p,z,j)
            r,a=u
            p,z,i=v,t[1],t[0]+int(not reverse)
        else:
            if i==(0 if reverse else k): return p+((r,a,1-z),),z
            p,z,i=push((i-1 if reverse else i,z),(r,a),p)
            i+=int(reverse)
        up=not up

def last(p):
    y=reflect(p[:-1])
    if p[-1] is None: return y+(None,)
    r,a,c=p[-1]
    return y+((r,c,a),)

@memo
def reflect(p):
    if not p: return p
    if data(p)[0]==0: return last(p)
    x,z=p,0
    seen=set()
    while True:
        assert (x,z) not in seen
        seen.add((x,z))
        y,b=bridge(x,z)
        if b:
            assert sum(data(y)[2:4])<sum(data(p)[2:4])
        y=reflect(y) if b else last(y)
        x,z=bridge(y,b,True)
        if not z: return x
        x=last(x)

def sym(p):
    k,m,a,c,w=data(p)
    level=(a+c-m,2*w-m*(2*k+m-1))
    if level<(0,0): return reflect(p)
    if level>(0,0): return dual_path(reflect(dual_path(p)))
    return dual_path(p)

def encode(n,e):
    by_end={y:(x,a,b) for x,y,a,b in e}
    free=[]
    p=[]
    for y in range(n):
        if y not in by_end:
            free.append(y)
            p.append(None)
        else:
            x,a,b=by_end[y]
            i=free.index(x)
            free.pop(i)
            p.append((len(free)-i,a,b))
    return tuple(p)

def decode(p):
    e=[]
    free=[]
    for y,s in enumerate(p):
        if s is None: free.append(y)
        else:
            r,a,b=s
            e.append((free.pop(-1-r),y,a,b))
    return tuple(e)

from itertools import product
from math import comb, factorial
import sys

def matchings(v):
    if not v:
        yield ()
        return
    yield from matchings(v[:-1])
    for i,x in enumerate(v[:-1]):
        for rest in matchings(v[:i]+v[i+1:-1]):
            yield rest+((x,v[-1]),)

def dual(n,edges):
    closers={y:(x,a,b) for x,y,a,b in edges}
    old,new=[],[]
    out=[]
    for y in range(n):
        if y not in closers:
            old.append(y)
            new.append(y)
        else:
            x,a,b=closers[y]
            rank=old.index(x)
            old.pop(rank)
            z=new.pop(len(new)-1-rank)
            out.append((z,y,1-a,1-b))
    return tuple(out)

def weight(n,edges):
    # Direct definitions, independently of the rank rule.
    fixed=set(range(n))-{u for x,y,a,b in edges for u in (x,y)}
    w=0
    for x,y,a,b in edges:
        w+=sum(x<i<y for i in fixed)+sum(x<u<y<v for u,v,_,_ in edges)
        if a:
            w+=sum(i<y for i in fixed)+sum(u<y<v for u,v,_,_ in edges)
        if b:
            w+=2*(sum(i>y for i in fixed)+sum(u>y for u,_,_,_ in edges))
    return (len(fixed),sum(e[2] for e in edges),sum(e[3] for e in edges),w)

def test(n):
    hist=Counter()
    for base in matchings(tuple(range(n))):
        m=len(base)
        for bits in product(range(2),repeat=2*m):
            e=tuple((x,y,bits[2*i],bits[2*i+1]) for i,(x,y) in enumerate(base))
            k,a,b,w=weight(n,e)
            f=dual(n,e)
            assert dual(n,f)==e
            assert weight(n,f)==(k,m-a,m-b,m*(2*k+m-1)-w)
            p=encode(n,e)
            assert decode(p)==e and data(p)==(k,m,a,b,w)
            assert decode(dual_path(p))==f
            if k>0:
                for z in range(2):
                    assert bridge(*bridge(p,z),True)==(p,z)
            assert reflect(reflect(p))==p
            t=sym(p)
            assert sym(t)==p
            assert sym(dual_path(p))==dual_path(t)
            assert weight(n,decode(t))==(k,b,a,w)
            hist[k,a,b,w]+=1
    assert all(hist[k,b,a,w]==c for (k,a,b,w),c in hist.items())
    total=sum(comb(n,2*m)*factorial(2*m)*2**m//factorial(m) for m in range(n//2+1))
    assert hist.total()==total
    print(n,total,'OK',flush=True)
    return total

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    print('total',sum(test(n) for n in range(1+int(sys.argv[1] if len(sys.argv)>1 else 9))))

