"""Search for an arbitrary active power of 2 completing a given odd core."""
from itertools import combinations
from powerful_perfect import checks, local, primes_to


def complete(ell,m,s):
    if s<=m or s%2:
        return None
    T=s & -s
    if T<2**(ell+1):
        return None
    if T*(s-m)==(2**ell-1)*s:
        return (T//2)*m
    return None


def search():
    checks()
    # Classical calibration: 28 = 4*7, where sigma(7)=8.
    assert complete(1,7,8)==28
    odd_primes=primes_to(43)[1:]
    for ell in range(2,13):
        rows={p:[(p**e,local(p,e,ell)) for e in range(ell,ell+10)] for p in odd_primes}
        pairs=0
        hits=[]
        for p,q,r in combinations(odd_primes,3):
            for pp,sp in rows[p]:
                for qq,sq in rows[q]:
                    pq,spq=pp*qq,sp*sq
                    for rr,sr in rows[r]:
                        n=complete(ell,pq*rr,spq*sr)
                        if n is not None:
                            hits.append(n)
                        pairs+=1
        print(f'ell={ell} three-odd-prime cores={pairs} hits={hits}',flush=True)
    # Larger odd primes and exponents in two-odd-prime shapes.
    odd_primes=primes_to(199)[1:]
    for ell in range(2,17):
        rows={p:[(p**e,local(p,e,ell)) for e in range(ell,ell+20)] for p in odd_primes}
        pairs=0
        hits=[]
        for p,q in combinations(odd_primes,2):
            for pp,sp in rows[p]:
                for qq,sq in rows[q]:
                    n=complete(ell,pp*qq,sp*sq)
                    if n is not None:
                        hits.append(n)
                    pairs+=1
        print(f'ell={ell} two-odd-prime cores={pairs} hits={hits}',flush=True)


if __name__=='__main__':
    search()
