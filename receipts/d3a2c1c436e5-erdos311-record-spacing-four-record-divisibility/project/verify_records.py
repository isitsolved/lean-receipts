"""Recheck prime divisibility, record endpoints and the exact numerical inequalities."""
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, prod, isqrt
from pathlib import Path
import json
import sys


def primes(n):
    return [p for p in range(2, n+1) if all(p % q for q in range(2, isqrt(p)+1))]


def differences(v):
    return [abs(b-a) for a,b in combinations(v,2)]


def collisions(labels):
    return sum(a==b for a,b in combinations(labels,2))


def finite_checks():
    assert min(map(collisions,product(range(2),repeat=3)))==1
    assert min(map(collisions,product(range(2),repeat=5)))==4
    assert min(map(collisions,product(range(4),repeat=5)))==1
    assert min(collisions((0,0,0,0,k)) for k in range(2))==6
    assert min(collisions(t+(k,)) for t in product(range(2),repeat=4) for k in range(4))==2
    rate=F(625,766)
    eps=F(1,10**6)
    bounds=[F(106401,100000),F(10636,10000),F(1061,1000),F(105,100),F(1)]
    assert (F(5,2)+eps)/rate-2 < bounds[0]
    for q,r in zip(bounds,bounds[1:]):
        assert F(5,2) < rate*(3+4/q)
        assert (F(16,3)+eps+F(5,2)/q)/rate-2-3/q-4/q**2 < r
    assert rate*F(123,100)>1 and F(123,100)**10<8


def record_checks(path):
    rows=[json.loads(line) for line in Path(path).read_text().splitlines()]
    assert [r['n'] for r in rows]==list(range(1,len(rows)+1))
    rec=[]
    for r in rows:
        signed=F(r['signed_error'])
        assert sum((F(1,d) for d in r['witness']),F(-1))==signed and abs(signed)==F(r['delta'])
        if not rec or abs(signed)<abs(rec[-1][1]):
            rec.append((r['n'],signed))
    pair_count=0; four_count=0; endpoints=0
    for i,(n,x) in enumerate(rec):
        if i<1: continue
        L=lcm(*range(1,n+1))
        P=primes(n)
        def band(a,b):
            return prod(p for p in P if a<p<=b)
        d=prod(differences([0,x,rec[i-1][1]]))*L**3
        assert d.denominator==1 and d.numerator%band(F(n,2),n)==0 and d>0
        pair_count+=1
        if i<3:continue
        m=rec[i-1][0]
        if 3*m<2*n:continue
        z=prod(differences([0]+[v for k,v in rec[i-3:i+1]]))*L**10
        factor=band(F(n,2),n)**4*band(F(n,3),F(n,2))*band(m,n)**2*band(F(m,2),F(n,2))
        assert z>0 and z.denominator==1 and z.numerator%factor==0
        four_count+=1
        if i+1<len(rec):
            for j in range(i-3,i+1):
                assert F(rows[rec[j+1][0]-2]['delta'])==abs(rec[j][1])
            endpoints+=1
    print(f'{len(rows)} rows; {len(rec)} record levels; {pair_count} three-factor products; '
          f'{four_count} ten-factor products; {endpoints} four-record endpoint windows')


if __name__=='__main__':
    finite_checks()
    print('Five residue multiplicities and all rational contraction inequalities verified.')
    if len(sys.argv)>1:record_checks(sys.argv[1])
