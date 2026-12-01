"""Exact witnesses for nested grid lifting and smooth denominator cleanup."""
from fractions import Fraction
from math import lcm, prod
from random import Random
from count_minimizers import prime_power_layers


def mass(terms):
    return sum((Fraction(1, n) for n in terms), Fraction())


def dyadic(value):
    d = value.denominator
    assert 0 <= value <= 1 and d & (d-1) == 0
    return {d >> i for i in range(d.bit_length()) if value.numerator & (1 << i)}


def extend(grid, primes):
    D, lo, old = grid
    P = prod(primes)
    lower = lo + sum((Fraction(1,p) for p in primes), Fraction())
    assert lower <= Fraction(1,2) and all(D % p and 4*p <= D for p in primes)
    def solve(a):
        assert lower <= Fraction(a,D*P) <= 1
        total = 0
        terms = set()
        for p in primes:
            w = P//p
            d = D//2+1
            d += (a*pow(w,-1,p)-d) % p
            assert D <= 2*d and 4*d <= 3*D
            total += w*d
            block = {p*j for j in old(d)}
            assert not terms & block
            terms.update(block)
        assert (a-total) % P == 0
        base = old((a-total)//P)
        assert not base & terms
        terms.update(base)
        assert mass(terms) == Fraction(a,D*P) and all(D*P % n == 0 for n in terms)
        return terms
    return D*P, lower, solve


def local(p, target):
    if not target:
        return set()
    # Store a least-mass subset for each reached residue, updating from the previous layer.
    best = {0: (Fraction(0), ())}
    for j in range(1,p):
        inv = pow(j,-1,p)
        next_best = best.copy()
        for key,(weight,terms) in best.items():
            m = weight + Fraction(1,j)
            r = (key+inv)%p
            if m <= 1 and (r not in next_best or m < next_best[r][0]):
                next_best[r] = (m, terms+(j,))
        best = next_best
        if target in best:
            return set(best[target][1])
    raise AssertionError('The singleton reciprocal must have been reached')


def smooth(value, layers, common, T):
    assert common % value.denominator == 0
    left = value
    terms = set()
    for q,p in sorted(layers.items(),reverse=True):
        if p==2 or left.denominator % q:
            continue
        scaled = q*T*left
        residue = scaled.numerator*pow(scaled.denominator,-1,p)%p
        block = {q*T*j for j in local(p,residue)}
        assert not block & terms and all(common % n == 0 for n in block)
        terms.update(block)
        left -= mass(block)
        assert left.denominator % q and left >= 0
    base = dyadic(left)
    assert not base & terms
    terms.update(base)
    assert all(common % n == 0 for n in terms) and mass(terms)==value


def main():
    rng = Random(311)
    small = extend((32,Fraction(),lambda a: dyadic(Fraction(a,32))),[5,7])
    D,lo,solve = small
    for a in range((D*lo).__ceil__(),D+1):
        solve(a)
    deep = (128,Fraction(),lambda a: dyadic(Fraction(a,128)))
    for primes in ([17,19,23,29,31], [37,41,43]):
        deep = extend(deep,primes)
    D,lo,solve = deep
    for a in [D,D-1,(D*lo).__ceil__()]+[rng.randint((D*lo).__ceil__(),D) for _ in range(200)]:
        solve(a)
    b = 8192
    layers = prime_power_layers(b)
    common = lcm(*range(1,b+1))
    for _ in range(100):
        den = rng.choice([8,27,125,343])*rng.choice([11,13,17,19,23])*rng.choice([29,31,37,41,43])
        value = Fraction(rng.randint(den//3+1,den//2),den)
        smooth(value,layers,common,128)
    print('Exact nested-grid witnesses and 100 distinct-input smooth completion trials passed.')


if __name__ == '__main__':
    main()
