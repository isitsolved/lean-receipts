"""Exact finite checks used in the proof of the fourth-power greedy recurrence."""

from itertools import combinations

SEEDS = (1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 27)
LOW = 500_000
LIMIT = 10_000_000


def root_pool(limit):
    roots = set()
    for r in SEEDS:
        while r**4 < limit:
            roots.add(r)
            r *= 2
    return sorted(roots)


def subset_bits(roots):
    bits = 1
    for r in roots:
        bits |= bits << r**4
    return bits


def check():
    roots = root_pool(LIMIT)
    bits = subset_bits(roots)
    # Bits at the core residues 3 through 6, repeated every 16 positions.
    periods = (LIMIT + 15) // 16
    pattern = 120 * ((1 << (16 * periods)) - 1) // ((1 << 16) - 1)
    window = pattern & (((1 << (LIMIT - LOW)) - 1) << LOW)
    assert bits & window == window
    for r in range(1, 57, 2):
        before = subset_bits([x for x in roots if x < r])
        assert bool((before >> r**4) & 1) == (r not in SEEDS)
    for s in (1, 3, 4, 5, 6):
        residues = {
            (sum(u**4 for u in subset) + 16 * carry) % 256
            for subset in combinations(SEEDS, s)
            for carry in (3, 4, 5, 6)
        }
        assert residues == set(range(s, 256, 16))
    print("Checked the full core interval, all 28 odd roots below 57, and all 80 residue classes.")


if __name__ == "__main__":
    check()
