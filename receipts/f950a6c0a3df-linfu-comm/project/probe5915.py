"""Finite probes for posed-5915. Standard library, Python >=3.10.
Run python probe5915.py [max_n] (default 9). No network or dependencies.
"""
from collections import Counter
from itertools import permutations, product
import sys

def records(xs, low=True):
    r, v = 0, None
    for x in xs:
        if v is None or (x<v if low else x>v):
            r+=1
            v=x
    return r

def perm(p):
    # Exclude an adjacent ascent a<b followed by c<a and then d>b.
    n=len(p)
    u=n
    asc=0
    for i in range(1,n):
        if p[i-1]<p[i]:
            asc+=1
            u=min(u,p[i]-1)
            for j in range(i+1,n-1):
                if p[j]<p[i-1] and max(p[j+1:])>p[i]:
                    return
    return (records(reversed(p)),records(p),records(reversed(p),False),asc,u,p[0])

def inv(e):
    # A forbidden 110 ends in a value below an already repeated value.
    seen=set()
    bound=-1
    maxima=0
    h=0
    for i,x in enumerate(e):
        if x<bound:
            return
        if x in seen:
            bound=max(bound,x)
        seen.add(x)
        if x==i:
            maxima+=1
            h=i+1
    m=next(x for x in range(len(e)+1) if x not in seen)
    return (e.count(0),maxima,records(reversed(e)),len(e)-len(seen),m,h)

def project(counter, indices):
    ans=Counter()
    for key,v in counter.items():
        ans[tuple(key[i] for i in indices)]+=v
    return ans

def grow(prev):
    out=Counter()
    for (k,a,b,r),v in prev.items():
        out[k+1,a,b,r+1]+=v
        for t in range(1,k+1):
            # Promote a suffix of k-t zeros plus exactly one of the first t.
            for j in range(1,t+1):
                out[t,a+(j==1),b+(t<k or j==k),r]+=v
    return out

def main(N):
    prev=Counter({(1,1,1,0):1})
    fails=set()
    for n in range(1,N+1):
        ps=Counter(s for p in permutations(range(1,n+1)) if (s:=perm(p)))
        es=Counter(s for e in product(*map(range,range(1,n+1))) if (s:=inv(e)))
        if n>1:
            prev=grow(prev)
        A=project(ps,range(4))
        B=project(es,range(4))
        assert A==B==prev, (n,A-B,B-A)
        assert project(ps,(0,1,3,4,5))==project(es,(0,1,3,4,5))
        print(n,A.total(),len(A),'quadruple and growth rule OK')
        for label,extra in [('u/m',[4]),('first/h',[5]),('both',[4,5])]:
            ind=[0,1,2,3]+extra
            L,R=project(ps,ind),project(es,ind)
            if L!=R and label not in fails:
                fails.add(label)
                k=min((L-R).keys())
                print('first failure',label,n,k,L[k],R[k])
                if n<=7:
                    print('permutations:',[p for p in permutations(range(1,n+1)) if (s:=perm(p)) and tuple(s[i] for i in ind)==k])
                    print('inversions at same 4-tuple:',[e for e in product(*map(range,range(1,n+1))) if (s:=inv(e)) and s[:4]==k[:4]])
    print('No discrepancy through',N,'for:',{'u/m','first/h','both'}-fails)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    main(int(sys.argv[1]) if len(sys.argv)>1 else 9)
