"""Enumerate all possible gaps in the strict trace bound using rational pruning."""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt,prod
from functools import cache

def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def terms(p,a):return 2*a+1+F(4*a,p-1),F(1+2*a,p**a)-F(2*a,p**(a+1))
P=[p for p in range(2,1100) if prime(p)]
opt={p:[(a,*terms(p,a)) for a in range(1,21)] for p in P}
best=[F(1)]*(len(P)+1)
for i in reversed(range(len(P))):best[i]=best[i+1]*max([F(1)]+[l*v for _,l,v in opt[P[i]]])
threshold=F(3,2);res=[]
def visit(start,m,L,V,W):
    if m>1 and W+V>2:
        lo=max(1,int(1/V));hi=min((m-1)//2,int((L+1)/2))
        # The large-range proof is strict if 4n(m-n)>m(L+1).
        top=hi;bot=0
        while bot<top:
            mid=(bot+top+1)//2
            if 4*mid*(m-mid)<=m*(L+1):bot=mid
            else:top=mid-1
        if lo<=bot:res.append((m,lo,bot))
    for i in range(start,len(P)):
        p=P[i]
        if W*best[i]<=threshold:break
        if p>=11 and W*(3+F(4,p-1))*3/p<=threshold:break
        for a,l,v in opt[p]:
            neww=W*l*v
            if neww*best[i+1]<=threshold:
                if a>=3:break
                continue
            visit(i+1,m*p**a,L*l,V*v,neww)
visit(0,1,F(1),F(1),F(1));res.sort();print('moduli',len(res),'total integers',sum(b-a+1 for _,a,b in res),'max modulus',max(res),'max n',max(res,key=lambda r:r[2]),flush=True)
Path('strong-candidates.tsv').write_text(''.join(f'{m} {a} {b}\n' for m,a,b in res))
