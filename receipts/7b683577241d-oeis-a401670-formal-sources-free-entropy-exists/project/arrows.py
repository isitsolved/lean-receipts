"""Exact checkerboard expansion of finite torus counts, including component parity."""

from collections import defaultdict
from fractions import Fraction
from strip import powers, transfer


def geometry(width, height):
    black = [(r, c) for r in range(height) for c in range(width) if (r + c) % 2 == 0]
    at = {point: i for i, point in enumerate(black)}
    endpoints = []
    def corners(r, c):
        return [(r % height) * width + c % width,
                (r % height) * width + (c+1) % width,
                ((r+1) % height) * width + c % width,
                ((r+1) % height) * width + (c+1) % width]
    objects = []
    for r in range(height):
        for c in range(width):
            around = [((r+dr) % height, (c+dc) % width)
                      for dr in (0, -1) for dc in (0, -1)]
            endpoints.append(tuple(at[p] for p in around if p in at))
            a,b,d,e = corners(r,c)
            if (r,c) in at:
                objects.append(((1<<a)|(1<<b)|(1<<d)|(1<<e), 1<<at[r,c]))
            else:
                for i,j in [(a,e),(b,d)]:
                    objects.append(((1<<i)|(1<<j), 0))
    return endpoints, objects, len(black)


def enumerate_arrows(width, height):
    edges, objects, vertex_count = geometry(width,height)
    counts = defaultdict(int)
    def visit(start, removed, marked, d, h):
        parent = list(range(vertex_count))
        def representative(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v
        kept = [(a,b) for i,(a,b) in enumerate(edges) if not (removed>>i & 1)]
        for a,b in kept:
            parent[representative(a)] = representative(b)
        components = {representative(v):0 for v in range(vertex_count)
                      if not (marked>>v & 1)}
        for a,b in kept:
            components[representative(a)] += 1
        even = all(e%2 == 0 for e in components.values())
        counts[(d,h,len(components),even)] += 1
        for i in range(start, len(objects)):
            support, mark = objects[i]
            if not (removed & support):
                visit(i+1, removed | support, marked | mark,
                      d + int(mark == 0), h + int(mark != 0))
    visit(0,0,0,0,0)
    return counts


def partition(counts, sites, u, v, component_weight=True):
    total = Fraction(0)
    for (d,h,c,even), multiplicity in counts.items():
        if component_weight and not even:
            continue
        weight = 2 ** (sites//2+1) * multiplicity * (Fraction(u,4)**d) * (Fraction(v,4)**h)
        if component_weight:
            weight *= Fraction(2) ** (c-1)
        total += weight
    return total


def main():
    width = height = 4
    counts = enumerate_arrows(width,height)
    sites = width*height
    unweighted = partition(counts,sites,1,1)
    baseline = partition(counts,sites,1,1,False)
    scalar = partition(counts,sites,0,0)
    bad = sum(n for (d,h,c,even),n in counts.items() if not even)
    assert unweighted == sum(powers(transfer(width),[height])[height])
    assert scalar == 2**(sites//2+1)
    print("4x4 independent selections=%d, failing component parity=%d" % (sum(counts.values()),bad))
    print("physical=%s, parity-free baseline=%s, exactly soluble point=%s" % (unweighted,baseline,scalar))


if __name__ == "__main__":
    main()
