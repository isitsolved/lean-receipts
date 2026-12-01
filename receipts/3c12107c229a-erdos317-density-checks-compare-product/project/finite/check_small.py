"""Cross-check the large-prime obstructions, and decide all small exceptions directly."""
from math import gcd, isqrt, lcm

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

def signed_witness(n):
    L=lcm(*range(1,n+1))
    # One signed vector for each reachable numerator.
    represent={0: ()}
    for j in range(1,n+1):
        fresh={}
        for u,w in represent.items():
            for s in (-1,0,1):
                fresh.setdefault(u+s*(L//j),w+(s,))
        represent=fresh
    return represent.get(1)

def direct(n,L):
    return any(prime(p) and (L//p)%p not in {1,p-1} for p in range(n//2+1,n+1))

if __name__=='__main__':
    L=1
    for n in range(1,1001):
        L=lcm(L,n)
        if n<=12:
            w=signed_witness(n)
            print(n,'equality' if w else 'strict',w if w else '')
            if w:
                assert sum(sign*(L//j) for j,sign in enumerate(w,1))==1
                assert not direct(n,L)
        else:
            assert direct(n,L),n
    print('Independent prime obstruction at every 13 <= n <= 1000')
