"""Second, prefix-preserving bijection and Callan encoding. Python 3.10+.
The Lean bijection orders entire six-statistic fibers. This variant
uses smaller ordered matches at the two trailing-word identities.
"""
from functools import cache
from itertools import permutations
from collections import defaultdict
from probe5915 import perm, inv

def std(w):
    seq=sorted(w)
    return tuple(seq.index(a)+1 for a in w)

def trailing(w):
    tops=[b for a,b in zip(w,w[1:]) if a<b]
    return (min([w[0]]+tops),len(tops)+1)

@cache
def pairs(size):
    # Match T A_s and (J-T) A_s separately. Order each bag lexicographically.
    left,right=defaultdict(list),defaultdict(list)
    for w in permutations(range(1,size+1)):
        stats=perm(w)
        if stats:
            i,_,r,*_=stats
            q,d=trailing(w)
            for s in range(1,i):
                left['T',s,q,d,r+1].append((w,0))
                for j in range(1,s+1):
                    left['K',s,q,d,r+(i>s+1)].append((w,j))
        for cut in range(1,size):
            b,c=w[:cut],w[cut:]
            if not perm(b) or not perm(c): continue
            if any(y<=max(c) for x,y in zip(b,b[1:]) if x<y): continue
            kind='T' if b[0]>max(c) else 'K'
            q,d=trailing(b)
            q2,d2=trailing(c)
            r=perm(w)[2] if stats else sum(a>max(w[i+1:],default=0) for i,a in enumerate(w))
            right[kind,perm(c)[0],min(q,q2),d+d2,r].append((b,c))
    assert left.keys()==right.keys()
    f,g={},{}
    for key in left:
        kind,s,*_=key
        for (w,j),(b,c) in zip(sorted(left[key]),sorted(right[key]),strict=True):
            f[kind,s,w,j]=(b,c)
            g[kind,b,c]=(w,j)
    return f,g

def match(D,kind,s,j=0):
    b,c=pairs(len(D))[0][kind,s,std(D),j]
    l=sorted(D)
    return tuple(tuple(l[i-1] for i in v) for v in (b,c))

def unmatch(B,C,kind):
    l=sorted(B+C)
    b,c=[tuple(l.index(i)+1 for i in w) for w in (B,C)]
    w,j=pairs(len(l))[1][kind,b,c]
    return tuple(l[i-1] for i in w),j

def child(p,t,j):
    """j=0 inserts a new leaf. Otherwise 1<=j<=t<=rmin(p)."""
    w=tuple(i+1 for i in p)
    a=w.index(2)
    A,D=w[:a],w[a+1:]
    if not j: return A+(1,2)+D
    if t==1: return w+(1,)
    if j==1:
        B,C=((),D) if t==perm(p)[0] else match(D,'T',t-1)
        return A+(2,)+B+(1,)+C
    if j==t: B,C=(D,()) if t==2 else match(D,'T',t-2)
    else: B,C=match(D,'K',t-2,j-1)
    return A+(1,)+B+(2,)+C

def parent(w):
    t=perm(w)[0]
    a,b=w.index(1),w.index(2)
    if a==len(w)-1: return tuple(x-1 for x in w[:-1]),1,1
    A=w[:min(a,b)]
    B=w[min(a,b)+1:max(a,b)]
    C=w[max(a,b)+1:]
    if b<a: D,j=(unmatch(B,C,'T')[0] if B else C),1
    elif not B: D,j=C,0
    elif not C: D,j=B,t
    elif B[0]>max(C): D,j=unmatch(B,C,'T')[0],t
    else:
        D,i=unmatch(B,C,'K')
        j=i+1
    return tuple(x-1 for x in A)+(1,)+tuple(x-1 for x in D),t,j

def lift(e,t,j):
    out=[0]
    r=0
    for a in e:
        if a: out.append(a+1)
        else:
            r+=1
            out.append(int(bool(j) and (r>t or r==j)))
    return tuple(out)

def forward(p):
    if len(p)<2: return (0,)*len(p)
    w,t,j=parent(p)
    return lift(forward(w),t,j)

def backward(e):
    if len(e)<2: return (1,)*len(e)
    t=e.count(0)
    mask=[a for a in e[1:] if a<2]
    j=mask.index(1)+1 if 1 in mask else 0
    return child(backward(tuple(max(0,a-1) for a in e[1:])),t,j)

# A forest is the tuple of children of the implicit root 0.
def raise_labels(F):
    return tuple((a+1,raise_labels(C)) for a,C in F)

def tree(p):
    if not p: return ()
    if len(p)==1: return ((1,()),)
    w,t,j=parent(p)
    F=raise_labels(tree(w))
    if not j: return ((1,()),)+F
    start=t-j
    end=start+len(F)-t+1
    return F[:start]+((1,F[start:end]),)+F[end:]

def tree_stats(F):
    rec=[]
    def visit(nodes,d,p):
        for a,C in nodes:
            rec.append((a,d,p+1,not C))
            visit(C,d+1,a)
    visit(F,1,0)
    leaf=[a for a,_,_,l in rec if l]
    assert leaf==sorted(leaf)
    n,dep,par,_=max(rec)
    # Undo the growth. Labels at each stage are consecutive from the current minimum.
    G=F
    score=0
    for i in range(1,n+1):
        a=next(j for j,(x,_) in enumerate(G) if x==i)
        B=G[a][1]
        score+=int(bool(B) and (len(B)>1 or a==0))
        G=G[:a]+B+G[a+1:]
    return len(F),dep,score+1,len(leaf)-1,leaf[0],par

if __name__=='__main__':
    import sys
    if not __debug__: raise RuntimeError("Enable assertions")
    for n in range(1,int(sys.argv[1]) + 1 if len(sys.argv)>1 else 9):
        count=0
        trees=set()
        for p in permutations(range(1,n+1)):
            a=perm(p)
            if not a: continue
            e=forward(p)
            T=tree(p)
            assert a==inv(e)==tree_stats(T) and backward(e)==p,(p,a,e,T)
            trees.add(T)
            count+=1
        assert count==len(trees)
        print(n,count,flush=True)

