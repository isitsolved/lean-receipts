"""Certify entropy, strict feasibility, and dimension by exact fractions."""
from collections import defaultdict,deque
from fractions import Fraction as F
from pathlib import Path
import json
from dusart_cert import small_log

w=Path(__file__).parent
S=[2,3,5,7,11,13,17,19,23];rs=list(range(1,14));C=F(4029639598,25970038185)
a={r:F(1,(r+1)*(2*r+1)) for r in rs};b={p:C/(p-1) for p in S}
E=[(r,p) for r in rs for p in S if r<p<=2*r+1]
y={int(p):F(v) for p,v in json.loads((w/'entropy-multipliers.json').read_text()).items()}
assert sum(a.values())==sum(b.values()) and all(v>0 for v in y.values())
z={r:sum(y[p] for i,p in E if i==r) for r in rs}
x={(r,p):a[r]*y[p]/z[r] for r,p in E}
# Correct residual column errors along a spanning tree, leaving row sums fixed.
graph=defaultdict(list)
for r,p in E:graph[r].append(-p);graph[-p].append(r)
parent={1:0};order=[1]
for i in order:
    for j in graph[i]:
        if j not in parent:parent[j]=i;order.append(j)
need={r:a[r]-sum(x[i,p] for i,p in E if i==r) for r in rs}
need.update({-p:b[p]-sum(x[i,j] for i,j in E if j==p) for p in S})
for i in reversed(order[1:]):
    j=parent[i];edge=(i,-j) if i>0 else (j,-i)
    x[edge]+=need[i];need[j]-=need[i]
assert need[1]==0 and len(order)==len(rs)+len(S) and all(t>0 for t in x.values())
assert all(sum(x[i,p] for i,p in E if i==r)==a[r] for r in rs)
assert all(sum(x[i,j] for i,j in E if j==p)==b[p] for p in S)
# For arbitrary rational arguments, round the reduced mantissa outwards on a
# fine rational grid so that the atanh tail calculation stays small.
def log(q):
    if q<1:
        l,h=log(1/q);return -h,-l
    t=0
    while q>2:q/=2;t+=1
    grid=10**14;u=q*grid
    lo=F(u.numerator//u.denominator,grid);hi=F(-(-u.numerator//u.denominator),grid)
    l=small_log(lo)[0];h=small_log(hi)[1];ll,hh=small_log(F(2))
    return l+t*ll,h+t*hh
low=sum(v*log(a[r]/v)[0] for (r,p),v in x.items())
high=sum(v*log(z[r])[1] for r,v in a.items())-sum(v*log(y[p])[0] for p,v in b.items())
assert 0<high-low<F(1,10**11)
scale=10**11;floor=lambda v:v.numerator//v.denominator
print('rows',len(a),'columns',len(b),'edges',len(E),'dimension',len(E)-len(order)+1)
print('H between',F(floor(low*scale),scale),'and',F(-floor(-high*scale),scale))
print('decimal checks',float(low),float(high),'smallest strictly positive edge',float(min(x.values())))
print('forced row 1 and 2 probabilities',float(b[2]/a[1]),float((b[3]-(a[1]-b[2]))/a[2]))
