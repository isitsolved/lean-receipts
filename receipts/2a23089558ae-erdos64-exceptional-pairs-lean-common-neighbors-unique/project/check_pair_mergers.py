"""Independent checks of the local graph operations used in the proof."""
from collections import Counter
from itertools import combinations


def graph(n, edges):
    neighbors = [0] * n
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    return neighbors


def vertices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def has_square(g):
    return any((g[a] & g[b]).bit_count() >= 2 for a, b in combinations(range(len(g)), 2))


def merge(g, s, t):
    # The t slot stays isolated, allowing direct comparison of all other degrees.
    edges = set()
    for a, row in enumerate(g):
        for b in vertices(row):
            if a >= b:
                continue
            u, v = (s if w == t else w for w in (a, b))
            if u != v:
                edges.add(tuple(sorted((u, v))))
    return graph(len(g), edges)


def contains_path(g, a, b, steps):
    def walk(v, remaining, visited):
        if v == b:
            return remaining == 0
        if remaining == 0:
            return False
        return any(walk(w, remaining - 1, visited | (1 << w)) for w in vertices(g[v] & ~visited))
    return walk(a, steps, 1 << a)


def contains_cycle(g, size):
    def walk(start, v, used, left):
        if left == 0:
            return bool(g[v] & (1 << start))
        return any(walk(start, w, used | (1 << w), left - 1) for w in vertices(g[v] & ~used))
    return any(walk(v, v, 1 << v, size - 1) for v in range(len(g)))


def verify_pair(g, a, b, stats):
    q = merge(g, a, b)
    outer = (g[a] | g[b]) & ~(1 << a | 1 << b)
    assert q[a].bit_count() == outer.bit_count()
    for v in range(len(g)):
        if v not in (a, b):
            lost = bool((g[a] & g[b]) & (1 << v))
            assert q[v].bit_count() == g[v].bit_count() - lost
    assert contains_path(g, a, b, 4) == has_square(q)
    stats['pairs'] += 1
    if has_square(q):
        stats['new squares'] += 1
    for v in vertices(g[a] & g[b]):
        stats['common cubic' if g[v].bit_count() == 3 else 'other common'] += 1


def main():
    stats = Counter()
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            g = graph(n, [e for i, e in enumerate(pairs) if mask & (1 << i)])
            if has_square(g):
                continue
            stats['square-free graphs'] += 1
            for a, b in pairs:
                verify_pair(g, a, b, stats)
    print(dict(stats))
    for n, b, expected in [(9, 1, {8}), (12, 4, {4, 8}), (16, 8, {8}), (17, 1, {16})]:
        g = graph(n, [(i, (i + 1) % n) for i in range(n)])
        q = merge(g, 0, b)
        for k in [4, 8, 16]:
            assert contains_path(g, 0, b, k) == (k in expected)
            assert contains_cycle(q, k) == (k in expected)
    print('Four specified cycle-graph pairs checked for lengths 4, 8 and 16.')


if __name__ == '__main__':
    main()
