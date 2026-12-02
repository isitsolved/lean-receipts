"""Independent integer-polynomial checks of the wave-profile proof.

A polynomial is stored by its (clique size, level) monomial.  No third-party
libraries or numeric substitutions are used.
"""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
import argparse
from compare_burning import waves


def mul(lhs, rhs):
    result = Counter()
    for (u, i), a in lhs.items():
        for (v, j), b in rhs.items():
            result[u+v, i+j] += a*b
    return result


def shift(poly, x, q):
    return Counter({(r+x, s+q): c for (r, s), c in poly.items()})


one = Counter({(0, 0): 1})


@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return Counter()
    if k == 0 or n == k:
        return one
    return gaussian(n-1, k-1) + shift(gaussian(n-1, k), 0, k)


@cache
def product(r, h):
    result = one
    for j in range(r, h):
        result = mul(result, one + shift(one, 1, j))
    return result


def tri(p):
    return p*(p-1)//2


@cache
def edge(u, v):
    A = Counter()
    B = Counter()
    for p in range(1, v+1):
        A.update(shift(mul(gaussian(v-1, p-1), gaussian(u+p-1, p)), p, tri(p)))
    for p in range(1, u+1):
        B.update(shift(mul(gaussian(u, p), gaussian(p+v-1, v)), p, tri(p)))
    left = Counter()
    right = Counter()
    for r in range(1, min(u,v)+1):
        shared = shift(mul(gaussian(u,r), gaussian(v-1,r-1)), r, 3*tri(r))
        left.update(mul(shared, product(r, v)))
        right.update(mul(shared, product(r, u)))
    assert A == left and B == right and mul(product(0,u), A) == mul(product(0,v), B)
    return A, B


@cache
def predicted(w):
    if not w:
        return one
    lhs, rhs = product(0, w[0]), product(0, w[-1])
    for u, v in zip(w,w[1:]):
        a,b = edge(u,v)
        lhs, rhs = mul(lhs,a), mul(rhs,b)
    assert lhs == rhs
    return lhs


def compositions(n):
    if n == 0:
        yield ()
    for i in range(1,n+1):
        for tail in compositions(n-i):
            yield (i,) + tail


def configs(n,d):
    for c in combinations_with_replacement(range(n+d),n):
        for b in combinations_with_replacement(range(n+1),d):
            yield c,b


def statistic(n,d,config,cti):
    c,b=config
    wave=waves(c,b,cti)
    if wave is None:
        return None
    return tuple(x+y for x,y in zip(*wave)), tri(n)+n*d-sum(c)-sum(b)


def biject(n,d,config):
    """The rank bijection from CTI to ITC at fixed wave profile and level."""
    key=statistic(n,d,config,True)
    if key is None:
        raise ValueError("The sandpile configuration must be recurrent.")
    domain=[]
    target=[]
    for v in configs(n,d):
        if statistic(n,d,v,True)==key:
            domain.append(v)
        if statistic(n,d,v,False)==key:
            target.append(v)
    assert len(domain)==len(target)
    return target[domain.index(config)]


def verify(max_total, max_edge):
    for u in range(1,max_edge+1):
        for v in range(1,max_edge+1):
            edge(u,v)
    print("Exact two-variable local identities checked:", max_edge**2, flush=True)
    models = stable = recurrent = profiles = 0
    for size in range(max_total+1):
        for n in range(size+1):
            d=size-n
            tables=[Counter(),Counter()]
            for config in configs(n,d):
                stable+=1
                keys=[statistic(n,d,config,cti) for cti in (True,False)]
                assert (keys[0] is None)==(keys[1] is None)
                if keys[0] is not None:
                    recurrent+=1
                    for line,key in zip(tables,keys):
                        line[key]+=1
            formula=Counter()
            for w in compositions(size):
                for (n1,ell),count in predicted(w).items():
                    if n1==n:
                        formula[w,ell]+=count
            assert tables[0]==formula==tables[1], (n,d,tables[0]-formula)
            profiles+=len(formula)
            models+=1
    print("Total size <=",max_total,"models",models,"stable",stable,"recurrent",recurrent,
          "nonempty (profile, level) classes",profiles, flush=True)


if __name__ == '__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('--max-total',type=int,default=8)
    cli.add_argument('--max-edge',type=int,default=12)
    args=cli.parse_args()
    verify(args.max_total,args.max_edge)
