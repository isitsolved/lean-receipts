"""Exhaustive check for Fang, Li & Lin, arXiv:2610.05665, Problem 7.1.
Python 3.10+, standard library. Run python check-posed4156.py [max_m] [max_H].
m counts real east steps; H is the maximum east-step height of B.
A final north tail does not affect the data. Include a virtual step at height 1.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, groupby, accumulate
from bisect import bisect_right
import sys

def differences(a):
    return tuple(x-y for x, y in zip(a, (0,) + a))

def floors(w):
    pairs = [(h, len(tuple(g))) for h, g in groupby(w)]
    return tuple(zip(*pairs))

def compositions(H):
    for k in range(H):
        for cuts in combinations(range(1, H), k):
            C = cuts + (H,)
            yield differences(C), C

def upper(B, lengths, outside, C):
    # At floor j at least j heights must be <= the boundary at its first step.
    d = len(lengths) - len(outside)
    u = [len(C)] * d
    for j, start in enumerate(accumulate((0,) + lengths[:-1]), 1):
        bound = B[start]
        required = j - bisect_right(outside, bound)
        if required > 0:
            u[required-1] = min(u[required-1], bisect_right(C, bound))
    for i in range(d-2, -1, -1):
        u[i] = min(u[i], u[i+1]-1)
    return tuple(u)

@lru_cache(None)
def rank_box(u):
    return frozenset(s for s in combinations(range(1, u[-1]+1), len(u))
                     if all(x <= y for x, y in zip(s, u)))

def block_return(B, P):
    selected = {h for h,b in zip(P, B) if h == b}
    for h in reversed(P):
        if h+1 in selected:
            selected.add(h)
    return len(selected)

def check(M, K):
    totals = [Counter(), Counter()]
    for H in range(1, K+1):
        choices = list(compositions(H))
        for m in range(1, M+1):
            words = [(1,) + w for w in combinations_with_replacement(range(1,H+1), m)]
            info = {w: floors(w) for w in words}
            for B in words:
                if B[-1] != H:
                    continue
                vc = differences(info[B][0])
                paths = [w for w in words if all(x<=y for x,y in zip(w,B))]
                for c, C in choices:
                    if len(c)<len(vc) or any(x>y for x,y in zip(c,vc)):
                        continue
                    ones = len(c)==H
                    counts = totals[int(ones)]
                    counts['boundary_composition_pairs'] += 1
                    counts['triples'] += len(paths)
                    rank = {x:i for i,x in enumerate(C,1)}
                    groups = defaultdict(dict)
                    for P in paths:
                        hs, lengths = info[P]
                        outside = tuple(x for x in hs if x not in rank)
                        s = tuple(rank[x] for x in hs if x in rank)
                        run = next((i for i,x in enumerate(C) if x not in hs),len(C))
                        assert run == sum(i==x for i,x in enumerate(s,1))
                        group = groups[lengths,outside]
                        assert s not in group
                        group[s] = (run,P)
                    counts['groups'] += len(groups)
                    for (lengths,outside), group in groups.items():
                        u = upper(B, lengths, outside, C)
                        assert group.keys() == rank_box(u), (B,c,lengths,outside,u)
                        joint = Counter()
                        for s,(run,P) in group.items():
                            ret = sum(x==y for x,y in zip(s,u))
                            if ones:
                                assert ret == block_return(B,P), (B,P)
                            joint[run,ret] += 1
                            counts['off_diagonal'] += int(run!=ret)
                        assert all(joint[b,a]==n for (a,b),n in joint.items()), (B,c,group)
    for name, result in zip(('Problem 7.1','All ones control'), totals):
        print(name, dict(result))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check(int(sys.argv[1]) if len(sys.argv)>1 else 6,
          int(sys.argv[2]) if len(sys.argv)>2 else 6)
