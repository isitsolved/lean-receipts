"""Independent enumeration of the two orders. No transition-probability recursion."""
from itertools import permutations
from collections import Counter
from fractions import Fraction as Q
from math import factorial
from law import local
import sys
if not __debug__: raise RuntimeError("Enable assertions")

def check(a,b):
    # Missing rows are -a,...,-1 and 1,...,b relative to a solid centre.
    rows=tuple(range(-a,0))+tuple(range(1,b+1))
    r=a+b
    def solo(u):
        l=h=0
        for x in u:
            if x<l-2 or x>h+2:return False
            l,h=min(x,l),max(x,h)
        return True
    perms=list(permutations(rows))
    fail=[p for p in perms if not solo(p)]
    # Search all pairs of available prefix lengths by direct reachability.
    def frontier(p,q):
        A=[(0,0)]
        seen={(0,0)}
        done=[]
        for i,j in A:
            m=(0,)+p[:i]+q[:j]
            l,h=min(m),max(m)
            if l==-a and h==b:
                done.append((i,j))
                continue
            if i<r and l-2<=p[i]<=h+2 and (i+1,j) not in seen:
                A.append((i+1,j));seen.add((i+1,j))
            if j<r and l-2<=q[j]<=h+2 and (i,j+1) not in seen:
                A.append((i,j+1));seen.add((i,j+1))
        return sorted((i,j) for i,j in done if not any(k<=i and s<=j and (k,s)!=(i,j) for k,s in done))
    hist=Counter()
    for i,p in enumerate(fail):
        for j,q in enumerate(fail[:i+1]):
            l,r0=abs(p[0])<=2,abs(q[0])<=2
            if not (l or r0):continue
            if l and not solo((p[0],)+q):continue
            if r0 and not solo((q[0],)+p):continue
            G=frontier(p,q)
            assert len(G) in (2,3) and all(min(x)>0 for x in G)
            hist[len(G)]+=1 if i==j else 2
    unit=Q(r*r,factorial(r)**2)
    assert (unit*sum(hist.values()),unit*hist[3])==local((a,b)),(a,b,hist,local((a,b)))
    return hist
def main(n=6):
    for r in range(1,n+1):
        H=Counter()
        for a in range(r//2+1):
            t=check(a,r-a);H.update(t)
            if a*2<r:H.update(t)
        print(r,(r+1)*factorial(r)**2,H[2],H[3],flush=True)
if __name__=="__main__":main(*map(int,sys.argv[1:]))

