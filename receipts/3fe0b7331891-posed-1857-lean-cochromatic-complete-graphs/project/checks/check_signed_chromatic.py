"""Reproduce the two partition-count rows and the switching obstruction."""
from itertools import combinations
from functools import cache

NEGATIVE = [
    {(1, 5), (2, 6), (3, 6), (1, 7), (2, 7), (4, 7), (5, 7), (6, 7)},
    {(1, 5), (2, 6), (3, 6), (2, 7), (3, 7), (4, 7)},
]
VERTICES = range(8)


def inspect(edges):
    negative_triangles = {triple for triple in combinations(VERTICES, 3)
                          if sum(pair in edges for pair in combinations(triple, 2)) % 2}
    absent = [pair for pair in combinations(VERTICES, 2)
              if not any(set(pair) <= set(triple) for triple in negative_triangles)]
    admissible = {mask for mask in range(1, 256)
                  if all(triple in negative_triangles for triple in combinations(
                      [i for i in VERTICES if mask >> i & 1], 3))}

    @cache
    def partitions(mask, k):
        if not mask:
            return int(k == 0)
        if k == 0:
            return 0
        anchor = mask & -mask
        return sum(partitions(mask ^ block, k - 1) for block in admissible
                   if block & anchor and block & mask == block)

    row = [partitions(255, k) for k in range(9)]
    deleted = [sum(partitions(255 ^ (1 << v), k) for v in VERTICES) for k in range(9)]
    return absent, row, deleted


if __name__ == '__main__':
    first, second = map(inspect, NEGATIVE)
    assert first[0] == [] and second[0] == [(2, 3)]
    assert first[1:] == second[1:]
    print('Pairs in zero negative triangles:', first[0], second[0])
    print('Common partition counts:', first[1])
    print('Common vertex-deletion sums:', first[2])
