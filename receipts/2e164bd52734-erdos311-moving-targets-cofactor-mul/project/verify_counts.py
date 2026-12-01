"""Independent include/exclude recurrence with suffix-gcd pruning and a small integer DP."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path
import json
import sys


def largest_factor_power(n):
    p = 2
    largest = 1
    while p * p <= n:
        q = 1
        while n % p == 0:
            q *= p
            n //= p
        largest = max(largest, q)
        p += 1
    return max(largest, n)


def recount(n, delta):
    base, tail = [], []
    for d in range(1, n + 1):
        if largest_factor_power(d) <= 11:
            base.append(d)
        else:
            tail.append(d)
    tail.sort(key=lambda d: (largest_factor_power(d), d), reverse=True)
    unit = lcm(*base)
    cap = int((1+delta)*unit)
    dp = [0] * (cap+1)
    dp[0] = 1
    for d in base:
        w = unit // d
        for i in range(cap, w-1, -1):
            dp[i] += dp[i-w]
    L = lcm(unit, *tail)
    weights = [L//d for d in tail]
    divs = [L//unit] * (len(tail)+1)
    for i in range(len(tail)-1, -1, -1):
        divs[i] = gcd(divs[i+1], weights[i])
    @lru_cache(maxsize=None)
    def visit(i, w):
        if w < 0 or w % divs[i]:
            return 0
        if i == len(tail):
            return dp[w//divs[i]]
        return visit(i+1, w) + visit(i+1, w-weights[i])
    vals = [visit(0, int((1+sign*delta)*L)) for sign in (-1, 1)]
    visit.cache_clear()
    return vals


def exhaustive(n):
    common = lcm(*range(1,n+1))
    counts = Counter({0:1})
    for d in range(1,n+1):
        counts.update({w+common//d:c for w,c in counts.items()})
    distance = min(abs(w-common) for w in counts if w != common)
    return Fraction(distance,common), [counts[common-distance], counts[common+distance]]


def main():
    first,last = map(int,sys.argv[1:]) if len(sys.argv)>1 else (1,200)
    rows = [json.loads(v) for v in Path(__file__).with_name('multiplicities.jsonl').read_text().splitlines()]
    for n in range(first,last+1):
        row=rows[n-1]
        assert row['n']==n
        delta=Fraction(row['delta'])
        expected=[row['below'],row['above']]
        assert recount(n,delta)==expected, n
        if n<=21:
            assert exhaustive(n)==(delta,expected), n
        print('verified', n, *expected,flush=True)


if __name__=='__main__':
    main()
