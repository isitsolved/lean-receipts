"""Independent coefficient-prefix bound from three disjoint Parseval tests."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import isqrt,prod
from pathlib import Path
import json
from VerifyAngle import N,D,T,nodes,losses

if not __debug__:raise SystemExit('enable assertions')
root=Path(__file__).resolve().parents[1]
schedule=json.loads((root/'schedule.json').read_bytes())['226']
attenuation=[int(line.split()[1]) for line in (root/'angle.log').read_text().splitlines()]
assert len(attenuation)==37
B=Q(745383,1000)


@cache
def upper(k):
    # Same intervals and outward roundings as the angular certificate.
    # Square each outward envelope BEFORE taking means and maxima.
    low=nodes()
    g=[(T-v)**2 for v in losses()]
    den=73*D**2
    num=4*k*(73-k)*10**6
    def score(r):
        return sum(g[isqrt((d-r*D//N)**2*num//den)]-T*T for d in low if d>r*D//N)
    return Q(max(N*T*T+score(-r)+score(1+r)for r in range(N)),N*T*T)


@cache
def step(j):
    return 157*256*prod(q for q,r in schedule if r<j)


@cache
def length(j):
    A=Q(attenuation[min(j,73-j)],N*T)
    sq=4*A*A*B**j*Q(73**(73-j),j**j*(73-j)**(73-j))
    if j==2:sq=min(sq,B*B)
    v=sq/(step(j)**2)
    s=isqrt(v.numerator//v.denominator)
    return s+(s*s*v.denominator<v.numerator)


def counts(k,start,stop,scale=1024):
    # Coefficient i, numbered from zero in order of increasing distance to
    # its translated center, has absolute centered value at least i*M/2.
    cases=[1]+[0]*scale
    total=1
    for j in range(start,stop+1):
        p=Q(scale*step(j)**2*k**j*(73-k)**(73-j),4*73**(73-j))/(B**j*upper(k))
        n=length(j)
        total*=n
        costs=Counter((p.numerator*i*i)//p.denominator for i in range(n))
        cases=[sum(w*cases[i-u] for u,w in costs.items() if u<=i) for i in range(scale+1)]
    return Q(sum(cases),total)


NUM=557351142019985755199602849048193282738911148645521147101942602939201
DEN=29061173919524329531727146785146624724299460966415751800946688000000000
BANDS=((14,2,27),(39,28,47),(55,48,73))

def reduction():
    assert [j for _,l,r in BANDS for j in range(l,r+1)]==list(range(2,74))
    assert 73*745382**72<9493**72*2**226*157**32<=73*745383**72
    assert len({q for q,k in schedule})==len(schedule)
    assert all(1<=k<=72 for q,k in schedule)
    ratio=Q(1)
    for k,j,l in BANDS:
        r=counts(k,j,l)
        ratio*=r
        print(k,j,l,'square upper',upper(k),'band ratio',r)
    base=prod(length(j)for j in range(2,74))
    assert base==608241907521798851614289543267975020782468002024048264926889744164454400000000000
    assert (ratio.numerator,ratio.denominator)==(NUM,DEN)
    assert (base*ratio).denominator==1 and 52*NUM<DEN
    print('original coefficient product',base)
    print('reduced coefficient product',base*ratio)
    print('factor',ratio)
    return ratio


if __name__=='__main__':reduction()
