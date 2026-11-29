"""Exhaustively check the first-row comparison and balanced-gap counts."""
from bisect import bisect_left
from itertools import combinations, permutations
from math import comb, factorial


def top_rows(permutation):
    insertion = []
    recording_top = []
    for time, value in enumerate(permutation, 1):
        for depth, row in enumerate(insertion):
            slot = bisect_left(row, value)
            if slot == len(row):
                row.append(value)
                if depth == 0:
                    recording_top.append(time)
                break
            row[slot], value = value, row[slot]
        else:
            if not insertion:
                recording_top.append(time)
            insertion.append([value])
    return insertion[0], recording_top


for n in range(1, 10):
    for permutation in permutations(range(1, n + 1)):
        values, times = top_rows(permutation)
        defect = n - len(values)
        changed = sum(permutation[t - 1] != v for v, t in zip(values, times))
        fix = sum(i == v for i, v in enumerate(permutation, 1))
        agreement = sum(v == t for v, t in zip(values, times))
        assert changed <= defect
        assert abs(fix - agreement) <= 2 * defect
    print(f"n={n}: verified both tableau bounds for {factorial(n)} permutations")

for m in range(1, 10):
    good = 0
    for a_positions in combinations(range(2 * m), m):
        for gap in range(2 * m + 1):
            good += 2 * bisect_left(a_positions, gap) == gap
    assert good == 4**m
    assert good == sum(comb(2 * j, j) * comb(2 * (m - j), m - j)
                       for j in range(m + 1))
    print(f"m={m}: verified {good} balanced word-gap pairs")
