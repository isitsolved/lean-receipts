"""Exact sorted-configuration enumeration for the complete split graph."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement


def waves(c, b, clique_first):
    n, d = len(c), len(b)
    p, q = 0, 0
    count_p, count_q = [], []
    while p < n or q < d:
        old_p, old_q = p, q
        if clique_first:
            p = sum(v <= old_p+old_q for v in c)
            q = sum(v <= p for v in b)
        else:
            q = sum(v <= old_p for v in b)
            p = sum(v <= old_p+q for v in c)
        if p == old_p and q == old_q:
            return None
        count_p.append(p-old_p)
        count_q.append(q-old_q)
    return tuple(count_p), tuple(count_q)


def counts(n,d):
    totals = [Counter(),Counter()]
    for c in combinations_with_replacement(range(n+d),n):
        for b in combinations_with_replacement(range(n+1),d):
            level = n*(n-1)//2+n*d-sum(c)-sum(b)
            both = [waves(c,b,first) for first in (True,False)]
            assert (both[0] is None) == (both[1] is None)
            if both[0] is None:
                continue
            for res, (pn,qn) in zip(totals,both):
                delay = sum(i*(p+q) for i,(p,q) in enumerate(zip(pn,qn)))
                res[tuple(x for x in pn if x),level,delay]+=1
    return totals


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('n',type=int)
    ap.add_argument('d',type=int)
    n,d=vars(ap.parse_args()).values()
    c,i=counts(n,d)
    print('configurations',sum(c.values()),'same by positive clique wave sizes',c==i)
    collapsed=[]
    for a in (c,i):
        h=Counter()
        for (_,q,t),v in a.items():
            h[q,t]+=v
        collapsed.append(h)
    print('full polynomials agree',collapsed[0]==collapsed[1]);print('first difference',next(iter((c-i).items()),None))
