"""Compare the profile product to literal chip firing, keeping every q coefficient."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement


def physical(clique, independent, first):
    n, d = len(clique), len(independent)
    heights = list(clique + independent)
    initial = heights.copy()
    # Every non-sink is adjacent to the sink.
    heights = [h+1 for h in heights]
    adjacency = [[j for j in range(n+d) if i != j and (i < n or j < n)]
                 for i in range(n+d)]
    degrees = [len(row)+1 for row in adjacency]
    fired = set()
    profile = []
    while True:
        w = 0
        for part in (first, not first):
            indices = range(n) if part else range(n, n+d)
            wave = [i for i in indices if heights[i] >= degrees[i]]
            for i in wave:
                heights[i] -= degrees[i]
                for j in adjacency[i]:
                    heights[j] += 1
            assert fired.isdisjoint(wave)
            fired.update(wave)
            w += len(wave)
        if w == 0:
            break
        profile.append(w)
    if len(fired) != n+d:
        return None
    assert heights == initial
    level = sum(initial)-n*(n-1)//2-n*d
    return tuple(profile), level


@lru_cache(None)
def gauss(n, k):
    if k < 0 or k > n:
        return ()
    if k == n or k == 0:
        return ((0, 1),)
    p = Counter(dict(gauss(n-1, k)))
    p.update({e+n-k: c for e, c in gauss(n-1, k-1)})
    return tuple(sorted(p.items()))


def factor(u, v, mode):
    result = Counter()
    limit = u if mode in ('P','B') else v
    for p in range(limit+1):
        if mode == 'P':
            factors = gauss(u,p), ((0,1),)
        elif mode == 'A':
            factors = gauss(v-1,p-1), gauss(u+p-1,p)
        else:
            factors = gauss(u,p), gauss(p+v-1,v)
        for e, c in factors[0]:
            for f, k in factors[1]:
                result[p, p*(p-1)//2+e+f] += c*k
    return result


def expected(w, n, use_cti):
    if not w:
        return Counter({0:1}) if not n else Counter()
    matrices = ([factor(w[0],0,'P')] + [factor(u,v,'A') for u,v in zip(w,w[1:])]
                if use_cti else
                [factor(u,v,'B') for u,v in zip(w,w[1:])] + [factor(w[-1],0,'P')])
    poly = {(0,0): 1}
    for matrix in matrices:
        new = Counter()
        for (a,e), c in poly.items():
            for (b,f), k in matrix.items():
                if a+b <= n:
                    new[a+b,e+f] += c*k
        poly = new
    return Counter({e:c for (a,e),c in poly.items() if a == n})


def compositions(m):
    if not m:
        yield ()
    for a in range(1,m+1):
        for rest in compositions(m-a):
            yield (a,)+rest


def check(n, d):
    obs = {True:Counter(), False:Counter()}
    stable = 0
    for c in combinations_with_replacement(range(n+d),n):
        for i in combinations_with_replacement(range(n+1), d):
            stable += 1
            for mode in obs:
                outcome = physical(c,i,mode)
                if outcome is not None:
                    obs[mode][outcome] += 1
    assert obs[True] == obs[False]
    for mode in obs:
        calculated = Counter()
        for w in compositions(n+d):
            for e, k in expected(w,n,mode).items():
                calculated[w,e] = k
        assert calculated == obs[mode], (n,d,mode)
    return stable, sum(obs[True].values()), len(obs[True])


if __name__ == '__main__':
    totals = [0,0,0]
    cases = [(n,s-n) for s in range(8) for n in range(s+1)] + [(4,4),(5,3)]
    for n,d in cases:
        counts = check(n,d)
        for i, c in enumerate(counts):
            totals[i] += c
        print(n,d,*counts)
    print('PASS', len(cases), *totals)
