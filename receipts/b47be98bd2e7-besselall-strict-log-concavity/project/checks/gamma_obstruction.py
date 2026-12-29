"""Exact test of the gamma-vector hypothesis, independent of the target row inequality."""
from fractions import Fraction as Q
if not __debug__: raise SystemExit("Use Python without -O for assertion checks.")
from functools import lru_cache
from math import comb
N,t=400,400
import sys
sys.setrecursionlimit(6000)
@lru_cache(None)
def r(k,m):
    if m==0:return Q(1)
    if k==0:return Q(0)
    return r(k-1,m)+r(k+1,m-1)/((t+k-1)*(t+k))
b=Q(1)
g={}
for k in range(225):
    g[k]=b*r(k,N-k)
    b*=Q(2*(2*t+2*k-1),(k+1)*(2*t+k-1)*(t+k))
for order in [N,2*N]:
    V=lambda k:g[k]/comb(order,k)
    l=V(223)/V(222)
    u=V(224)/V(223)
    print('ULC order',order,'p222, p223',float(l),float(u),'strictly increasing?', l<u)
    assert l<u
    if order==2*N:
        assert Q(32917,10**5)<l<Q(32918,10**5)<u<Q(32920,10**5)
        print('certified 32917/10^5 < p222 < 32918/10^5 < p223 < 32920/10^5')
