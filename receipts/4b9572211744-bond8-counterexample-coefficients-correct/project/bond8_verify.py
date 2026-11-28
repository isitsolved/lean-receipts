"""Verify the eight-vertex witness directly from weighted block merges. Python 3."""
from collections import defaultdict
from itertools import combinations


def mobius(n, edges):
    bottom = tuple((1 << v, 0) for v in range(n))
    # Strict lower ideals as bitsets. Every legal merge reduces block count by one.
    layer = {bottom: 0}
    mu_values = []
    while layer:
        next_layer = defaultdict(int)
        maxima = defaultdict(int)
        for partition, below in layer.items():
            subtotal = 0
            bits = below
            while bits:
                bit = bits & -bits
                subtotal += mu_values[bit.bit_length()-1]
                bits ^= bit
            mu = 1 if partition == bottom else -subtotal
            ideal = below | (1 << len(mu_values))
            mu_values.append(mu)
            maximal = True
            for (a,u),(b,v) in combinations(partition,2):
                if not any(((a >> i & b >> j) | (a >> j & b >> i)) & 1
                           for i,j in edges):
                    continue
                maximal = False
                rest = [block for block in partition if block not in ((a,u),(b,v))]
                for increment in (0,1):
                    upper = tuple(sorted(rest + [(a|b, u+v+increment)]))
                    next_layer[upper] |= ideal
            if maximal:
                maxima[sum(weight for _,weight in partition)] += mu
        if maxima:
            assert not next_layer
            return [maxima[j] for j in range(max(maxima)+1)], len(mu_values)
        layer = next_layer


path={(0,1),(1,2)}
cycle={(3,4),(4,5),(5,6),(6,7),(3,7)}
H=path|cycle
G=H|{(0,2),(3,6)}
assert H < G
if __name__ == '__main__':
    ph, hsize = mobius(8,H)
    pg, gsize = mobius(8,G)
    diff = [a-b for a,b in zip(pg,ph)]
    assert diff == [8,82,271,396,271,82,8]
    # D(t)=t^3 f(t+1/t); c_j = c_(6-j).
    assert diff==diff[::-1]
    a,b=diff[:2]
    c,d=diff[2]-3*a,diff[3]-2*b
    disc=b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    assert disc==-22364
    print('H:',hsize,'weighted partitions, coefficients:',ph)
    print('G:',gsize,'weighted partitions, coefficients:',pg)
    print('Difference:',diff,'cubic descending:',[a,b,c,d],'discriminant:',disc)
