"""Exact search for Gaber's Conjecture 3.5. Standard-library Python 3."""
from collections import Counter
from math import gcd, isqrt
import argparse


def primes_to(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = b'\0\0'
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return [i for i in range(2,n+1) if flags[i]]


def exponents(n):
    fs = Counter()
    p = 2
    while p*p<=n:
        while n%p==0:
            fs[p]+=1
            n//=p
        p = 3 if p==2 else p+2
    if n>1:
        fs[n]+=1
    return fs


def local(p,a,ell):
    return 1 if a<ell else 1+(p**(a+1)-p**ell)//(p-1)


def sigma(n,ell):
    answer=1
    for p,a in exponents(n).items():
        answer*=local(p,a,ell)
    return answer


def direct(n,ell):
    return sum(d for d in range(1,n+1)
               if n%d==0 and all(a>=ell for a in exponents(d).values()))


def checks():
    for ell in range(1,5):
        for n in range(1,257):
            assert sigma(n,ell)==direct(n,ell)
    assert sigma(6,1)==12 and sigma(28,1)==56
    assert sigma(6,2)==1 and sigma(12,2)==5 and sigma(144,2)==290


def search(bound,ell,primes):
    powers = [p**ell for p in primes]
    counts = Counter()
    hits = []
    best = None
    def visit(start,core,total):
        nonlocal best
        counts['cores']+=1
        quotient,rem=divmod(total,2*core)
        if not rem and gcd(quotient,core)==1 and core*quotient<=bound:
            if all(e<ell for e in exponents(quotient).values()):
                hits.append(core*quotient)
        if core>1:
            diff=abs(total-2*core)
            if best is None or diff*best[1]<best[0]*core:
                best=diff,core,total
        cap=bound//core
        for i in range(start,len(primes)):
            power=powers[i]
            if power>cap:
                break
            p=primes[i]
            loc=1+power
            while power<=cap:
                visit(i+1,core*power,total*loc)
                power*=p
                loc+=power
    visit(0,1,1)
    return counts['cores'],hits,best


if __name__=='__main__':
    pa=argparse.ArgumentParser()
    pa.add_argument('--bound',type=int,default=10**10)
    args=pa.parse_args()
    checks()
    primes=primes_to(isqrt(args.bound))
    # One active prime cannot attain 2. With two active primes, their product
    # of abundancies is <3. Any nontrivial inactive part then makes it <2.
    # The two-prime powerful case is ruled out in the accompanying proof.
    ell=2
    while 30**ell<=args.bound:
        usable=[p for p in primes if p**ell<=args.bound]
        count,hits,best=search(args.bound,ell,usable)
        print(f'ell={ell} cores={count} hits={hits} closest={best}',flush=True)
        ell+=1
