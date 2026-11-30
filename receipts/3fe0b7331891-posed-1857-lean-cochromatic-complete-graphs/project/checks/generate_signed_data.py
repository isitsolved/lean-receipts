"""Rebuild SignedData.lean from the two signed K8 edge lists.

Run `python generate_signed_data.py > SignedData.lean` next to check_signed_chromatic.py.
Each hexadecimal integer stores 256 nonnegative counts in base 2^32, smallest
vertex mask first. SignedTables.lean checks all counts against the recurrence.
"""
from itertools import combinations
from check_signed_chromatic import NEGATIVE, VERTICES


def submasks(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def pair_weights(negative_edges):
    weights = []
    for mask in range(256):
        pairs = list(combinations([i for i in VERTICES if mask >> i & 1], 2))
        weights.append(sum(
            all(((i, j) in negative_edges) == (((colors >> i) ^ (colors >> j)) & 1 == 0)
                for i, j in pairs)
            for colors in submasks(mask)
        ))
    return weights


def write_row(name, counts):
    assert len(counts) == 256 and all(0 <= value < 2**32 for value in counts)
    packed = sum(value << (32 * i) for i, value in enumerate(counts))
    print(f'def {name} : ℕ := {hex(packed)}')


if __name__ == '__main__':
    print('''import SignedMasks

namespace SignedExample

/-- Rows are encoded in base 2^32, ordered by the eight-bit vertex mask. -/
def packedEntry (row : ℕ) (m : Mask) := (row >>> (32*m.toNat)) % 4294967296
''')
    for name, edges in zip(['first', 'second'], NEGATIVE):
        weight = pair_weights(edges)
        write_row(name + 'Weights', weight)
        for zero, suffix in [(0, 'E'), (1, 'O')]:
            row = [int(mask.bit_count() <= zero) for mask in range(256)]
            for k in range(9):
                write_row(f'{name}{suffix}{k}', row)
                row = [sum(weight[subset] * row[mask ^ subset]
                           for subset in submasks(mask) if subset)
                       for mask in range(256)]
    print('\nend SignedExample')
