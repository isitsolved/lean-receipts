"""Enumerate partitions of E(K5) into matchings via matchings of its disjointness graph."""
from collections import Counter
from itertools import combinations, permutations

def main():
    edges = list(combinations(range(5), 2))
    house = [(0,1), (1,2), (2,3), (3,0), (0,4), (3,4)]
    houses = {frozenset(edges.index(tuple(sorted((p[i],p[j])))) for i,j in house)
              for p in permutations(range(5))}
    allowed = {(i,j) for i,j in combinations(range(10),2) if set(edges[i]).isdisjoint(edges[j])}
    def matchings(remaining, pairs):
        if not remaining:
            yield tuple(pairs)
            return
        i, *rest = remaining
        yield from matchings(rest,pairs)
        for j in rest:
            if (i,j) in allowed:
                yield from matchings([x for x in rest if x!=j],pairs+[(i,j)])
    totals = Counter()
    valid = Counter()
    for pairs in matchings(list(range(10)),[]):
        k = 10 - len(pairs)
        totals[k] += 1
        if all(any(i in h and j in h for i,j in pairs) for h in houses):
            valid[k] += 1
    print('Distinct house edge sets:', len(houses))
    for k in sorted(totals):
        print(k, totals[k], valid[k])
    assert set(valid)=={5,7}
if __name__=='__main__':
    main()
