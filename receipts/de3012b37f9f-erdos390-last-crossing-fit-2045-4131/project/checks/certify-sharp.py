"""Integer-only replay of the five exceptions above 2045 and the witness at 2045."""
from fractions import Fraction
from math import factorial, isqrt, prod
from pathlib import Path
import json
from dusart_cert import certificate, log_bounds
from verify390 import verify_relative
from shortage_weighted import weights

base=Path(__file__).parent
rows={r['n']:r for r in map(json.loads,(base/'sharp-lp-results.jsonl').read_text().splitlines())}
table=[tuple(map(int,r.split())) for r in (base/'independent-sharp.tsv').read_text().splitlines()]
assert table==[(2046,41),(2047,41),(2105,42),(2174,43),(2183,44)]
C=Fraction(4029639598,25970038185)
def check_cutoff(n,h):
    lo,hi=log_bounds(Fraction(n));assert h*hi<=C*n<(h+1)*lo

def valuation(x,p):
    e=0
    while not x%p:e+=1;x//=p
    return e

for n,h in table:
    check_cutoff(n,h)
    if n==2174:
        idx=next(int(r.split()[2]) for r in (base/'sharp-rejected.tsv').read_text().splitlines() if int(r.split()[0])==n)
        assert verify_relative(n,h,weights[idx]);print(n,'weighted omission proof',weights[idx]);continue
    data=rows[n];assert data['h']==h
    ws={int(p):v for p,v in data['weights'].items()}
    assert all(2<=p and all(p%q for q in range(2,isqrt(p)+1)) for p in ws)
    def score(m):return sum(val*valuation(m,p) for p,val in ws.items())
    target=factorial(n);V=[v for v in range(n+1,2*n+h+1) if target%v==0]
    t,rem=divmod(prod(V),target);assert not rem
    gap=score(t)-sum(max(0,score(v)) for v in V if t%v==0)
    assert gap==data['gap'] and gap>0;print(n,'exact valuation score gap',gap)
row=rows[2045];w=row['w'];check_cutoff(2045,41)
assert w==sorted(set(w)) and w[0]>2045 and w[-1]<=4131 and prod(w)==factorial(2045)
print('2045 witness',len(w),'distinct factors, max',w[-1]);print('All',len(certificate()[1]),'effective-tail polynomial coefficients are positive.')
