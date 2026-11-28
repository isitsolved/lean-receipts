"""Exact interval certificates for odd numbers with at most four prime factors."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod
from powerful_perfect import primes_to


@lru_cache(None)
def local_bounds(p,ell,ell_tail,d,d_tail):
    geometric=Fraction(p**(d+1)-1,(p-1)*p**d)
    exact=geometric+Fraction(1,p**(ell+d))
    return (geometric if ell_tail else exact,
            Fraction(p,p-1) if d_tail else exact)


def interval(primes,ell,ell_tail,ds,dt):
    edges=[local_bounds(p,ell,ell_tail,d,t) for p,d,t in zip(primes,ds,dt)]
    return prod(a for a,b in edges),prod(b for a,b in edges)


def choices(lo,was_tail,cap):
    return range(lo,cap+1) if was_tail else (lo,)


def refine(primes,box,cap):
    ell,et,ds,dt=box
    for l in choices(ell,et,cap):
        lt=et and l==cap
        for exps in product(*(choices(d,t,cap) for d,t in zip(ds,dt))):
            tails=tuple(t and e==cap for t,e in zip(dt,exps))
            low,high=interval(primes,l,lt,exps,tails)
            # Both strict exclusions are valid even for closed enclosing boxes.
            if low<=2<=high:
                yield (l,lt,exps,tails)


def certificate():
    first_primes=primes_to(31)[1:]
    triples=[]
    for p,q,r in combinations(first_primes,3):
        # A larger fourth prime only decreases the upper bound.
        s=next((z for z in primes_to(41) if z>r))
        if prod(Fraction(t,t-1) for t in (p,q,r,s))>2:
            triples.append((p,q,r))
    print('possible first three odd primes:',triples)
    cap=5
    unresolved=[]
    peak=Fraction(0)
    for z in triples:
        for ell in range(2,cap+1):
            for ds in product(range(cap+1),repeat=3):
                dt=tuple(d==cap for d in ds)
                lo,hi=interval(z,ell,ell==cap,ds,dt)
                assert hi<2 or lo>2, (z,ell,ds,lo,hi)
                if hi<2:
                    peak=max(peak,hi)
                    unresolved.append((z,ell,ds,dt,lo,hi))
    maxprime=int(2/(2-peak))
    print('largest subcritical upper bound:',peak,'fourth prime at most',maxprime)
    primes=primes_to(maxprime)
    candidates=[]
    for z,ell,ds,dt,lo,hi in unresolved:
        for p in primes:
            if p<=z[-1]:
                continue
            if hi*p<=2*(p-1):
                break
            for d in range(cap+1):
                a,b=local_bounds(p,ell,ell==cap,d,d==cap)
                if lo*a<=2<=hi*b:
                    candidates.append((z+(p,),(ell,ell==cap,ds+(d,),dt+(d==cap,))))
    print('boxes still containing 2 at cutoff',cap,':',len(candidates))
    for cap in (8,12,18,26):
        candidates=[(z,b) for z,box in candidates for b in refine(z,box,cap)]
        print('boxes still containing 2 at cutoff',cap,':',len(candidates))
        if not candidates:
            break
    if candidates:
        print('remaining exact cases or inconclusive intervals:',candidates[:12])
    return candidates


if __name__=='__main__':
    certificate()
