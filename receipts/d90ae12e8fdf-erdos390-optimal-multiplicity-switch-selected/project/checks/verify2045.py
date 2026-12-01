"""Independent exact optimum for the additional finite switching example."""
from pathlib import Path
from math import factorial, isqrt, prod
import json
from functools import cache
from fractions import Fraction
p=Path(__file__).parent
pos,neg=json.loads((p/'2045-exact.json').read_text());n=2045
assert pos['n']==neg['n']==n and pos['h']==40 and neg['h']==39
w=pos['w'];m=2*n+40
assert w==sorted(set(w)) and w[0]>n and w[-1]==m and prod(w)==factorial(n)
ws={int(p):v for p,v in neg['weights'].items()};assert all(k>=2 and all(k%i for i in range(2,isqrt(k)+1)) for k in ws)
V=[k for k in range(n+1,m) if factorial(n)%k==0];t,r=divmod(prod(V),factorial(n));assert r==0
@cache
def score(x):
    s=0
    for p,w in ws.items():
        while x%p==0:s+=w;x//=p
    return s
assert score(t)-sum(max(0,score(k)) for k in V if t%k==0)==neg['gap']>0
print('Exact f(2045)=4130. Excluding 4129 uses a valuation gap of',neg['gap'])
