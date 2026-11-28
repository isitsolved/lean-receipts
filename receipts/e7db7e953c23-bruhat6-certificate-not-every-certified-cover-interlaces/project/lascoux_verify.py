"""Exact search for Gao--Liu--Yang--Zhao Conjecture 6.3. Python 3 + SymPy."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product
from math import comb, lcm
import argparse

from sympy import Poly, symbols


def swap(seq, i):
    return seq[:i] + (seq[i+1], seq[i]) + seq[i+2:]


def reduced_word(w):
    """Strip right descents in one-line notation."""
    result = []
    while any(a > b for a, b in zip(w, w[1:])):
        i = next(i for i in range(len(w)-1) if w[i] > w[i+1])
        result.append(i)
        w = swap(w, i)
    return result[::-1]


@lru_cache(None)
def functional(w):
    """Pull evaluation at z=0 back through the divided differences."""
    n = len(w)
    word = reduced_word(w)
    common = lcm(*range(1, n)) if n > 1 else 1
    v = {(tuple(range(1, n+1)), 0): 1}
    for i in word:
        out = defaultdict(int)
        for (u, k), val in v.items():
            a, b = u[i:i+2]
            other = swap(u, i)
            c = val * (common // (a-b))
            out[u, k+1] += c
            out[other, k+1] -= c
            out[u, k] += a*c
            out[other, k] -= b*c
        v = {key: val for key, val in out.items() if val}
    return len(word), common**len(word), v


def mul(A, B, length):
    return [sum(A[i]*B[k-i] for i in range(k+1)) for k in range(length+1)]


class Evaluator:
    def __init__(self, lam, max_length):
        self.lam = lam
        self.length = max_length
        self.jets = {}

    def base_jets(self, u):
        if u not in self.jets:
            length = self.length
            one = [1] + [0]*length
            step = one
            for a, e in zip(u, self.lam):
                if e:
                    step = mul(step, [comb(e,k)*a**k if k <= e else 0
                                      for k in range(length+1)], length)
            rows = [one]
            for j in range(length+1):
                rows.append(mul(rows[-1], step, length))
            self.jets[u] = rows
        return self.jets[u]

    def values(self, w):
        degree_bound, den, terms = functional(w)
        vals = [0]*(degree_bound+2)
        for (u,k), c in terms.items():
            rows = self.base_jets(u)
            for j in range(len(vals)):
                vals[j] += c*rows[j][k]
        assert all(v % den == 0 for v in vals)
        return [v//den for v in vals]


def numerator(vals):
    diffs = vals[:]
    degree = -1
    while any(diffs):
        degree += 1
        diffs = [y-x for x,y in zip(diffs,diffs[1:])]
    assert degree < len(vals)-1
    coeff = [sum((-1)**k*comb(degree+1,k)*vals[h-k]
                 for k in range(min(h,degree+1)+1)) for h in range(len(vals))]
    assert all(v == 0 for v in coeff[degree+1:])
    while len(coeff)>1 and coeff[-1]==0:
        coeff.pop()
    assert coeff[0] == 1 and sum(coeff) != 0
    return tuple(coeff)


@lru_cache(None)
def all_real(coeff):
    if len(coeff) <= 2:
        return True
    p = Poly.from_list(list(reversed(coeff)), gens=symbols('t'))
    squarefree = p.sqf_part()
    return squarefree.count_roots() == squarefree.degree()


def literal(lam,w,j):
    terms = {tuple(j*a for a in lam): 1}
    for i in reversed(reduced_word(w)):
        out = defaultdict(int)
        for exps,c in terms.items():
            a,b = exps[i:i+2]
            for h in range(min(b,a+1),max(b,a+1)):
                exp = exps[:i] + (h,a+b-h) + exps[i+2:]
                out[exp] += c if a>=b else -c
        terms = {k:v for k,v in out.items() if v}
    return sum(terms.values())


def selftest():
    lam = (3,1,1,0)
    ev = Evaluator(lam,6)
    for w in permutations(range(4)):
        sample = ev.values(w)[:3]
        assert sample == [literal(lam,w,j) for j in range(len(sample))]
    w = (3,2,1,0)
    vals = Evaluator((3,2,1,0),6).values(w)
    assert vals == [(j+1)**6 for j in range(8)]
    assert numerator(vals) == (1,57,302,302,57,1)
    assert all_real((1,2,1)) and not all_real((1,0,1))


def partition(gaps):
    return tuple(sum(gaps[i:]) for i in range(len(gaps)+1))


def inspect(gaps, perms):
    lam = partition(gaps)
    ev = Evaluator(lam,max(functional(w)[0] for w in perms))
    for w in perms:
        coeff = numerator(ev.values(w))
        if not all_real(coeff):
            raise ValueError(('candidate',lam,tuple(i+1 for i in w),coeff))
    return len(perms)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=4)
    p.add_argument('--max-gap',type=int,default=3)
    p.add_argument('--staircase',action='store_true')
    p.add_argument('--cover-neighborhood',action='store_true')
    args = p.parse_args()
    selftest()
    if args.cover_neighborhood:
        seeds = [(1,0,4,5,3,2),(1,3,4,5,0,2)]
        family = set(seeds)
        for w in seeds:
            for i in range(5):
                family.add(swap(w,i))
                family.add(tuple(i+1 if a==i else i if a==i+1 else a for a in w))
        perms = sorted(family)
        gaps_to_test = set(product((0,1,2),repeat=5))
        for i in range(5):
            for a in (3,8,21):
                gaps_to_test.add(tuple(a if j==i else 1 for j in range(5)))
        print(f'{len(perms)} permutations and {len(gaps_to_test)} gap vectors')
    else:
        perms = list(permutations(range(args.n)))
        gaps_to_test = ([(1,)*(args.n-1)] if args.staircase else
                        product(range(args.max_gap+1),repeat=args.n-1))
    count = sum(inspect(gaps,perms) for gaps in gaps_to_test)
    print(f'{count} exact pairs checked, all numerators real-rooted')
