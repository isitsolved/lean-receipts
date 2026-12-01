"""Independent row checker. Uses projection onto disjoint prime blocks,
a sorted meet-in-the-middle interval search, and exact target decomposition.
Reads only N, the claimed fraction, and its witness from each row.
"""
import argparse
import bisect
import functools
import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction


def biggest_prime(n):
    for k in range(n, 1, -1):
        if n % k == 0 and all(k % i for i in range(2, math.isqrt(k) + 1)):
            return k
    return 1


def subsets(weights):
    sums = {0}
    for weight in weights:
        sums |= {s + weight for s in sums}
    return sums


def half_sums(parts, period):
    return sorted({sum(t) % period for t in itertools.product(*parts)})


def verify(row):
    n = row['n']
    assert 1 <= n < 143
    claimed = Fraction(row['delta'])
    chosen = row['witness']
    assert len(set(chosen)) == len(chosen) and all(1 <= i <= n for i in chosen)
    assert abs(sum((Fraction(1, i) for i in chosen), Fraction(-1))) == claimed > 0
    common = math.lcm(*range(1, n + 1))
    bound = claimed * common
    assert bound.denominator == 1
    bound = bound.numerator - 1
    blocks = defaultdict(list)
    for i in range(1, n + 1):
        blocks[biggest_prime(i)].append(common // i)
    projections = []
    for p, weights in sorted(blocks.items(), reverse=True):
        if p <= 7:
            break
        power = p
        while power * p <= n:
            power *= p
        residues = {s % power for s in subsets(weights)}
        projections.append((power, residues))
    selected = []
    period = 1
    for m, residues in projections:
        if period > 2 * bound:
            break
        selected.append((m, residues))
        period *= m
    parts = []
    for m, residues in selected:
        quotient = period // m
        idempotent = quotient * pow(quotient, -1, m)
        parts.append([a * idempotent % period for a in residues])
    # Interleave blocks to keep the two Cartesian products small.
    left = half_sums(parts[::2], period)
    right = half_sums(parts[1::2], period)
    survivors = set()
    for a in left:
        # x and y lie in [0,M), and B may exceed M if no projections remain.
        for multiple in range(-bound // period, 3 + bound // period):
            centre = multiple * period - a
            lo = bisect.bisect_left(right, centre - bound)
            hi = bisect.bisect_right(right, centre + bound)
            for b in right[lo:hi]:
                e = b - centre
                if e and all(e % m in residues for m, residues in projections[len(selected):]):
                    survivors.add(e)
    if not survivors:
        return 0
    # At every boundary the unprocessed groups have a common divisor g.
    # Record every possible current-block sum by residue class modulo g.
    # This second search splits even the 7-smooth core by largest prime;
    # it shares neither the bit-set core nor the witness finder with the generator.
    stages = []
    gcd_rest = 0
    max_rest = 0
    for p, weights in sorted(blocks.items()):
        by_residue = defaultdict(list)
        for v in subsets(weights):
            by_residue[v % gcd_rest if gcd_rest else v].append(v)
        stages.append((gcd_rest, max_rest, by_residue))
        gcd_rest = math.gcd(gcd_rest, *weights)
        max_rest += sum(weights)
    stages.reverse()

    @functools.lru_cache(maxsize=200000)
    def reachable(index, target):
        g, limit, buckets = stages[index]
        if g == 0:
            return target in buckets
        for part in buckets.get(target % g, ()):
            if part <= target <= part + limit and reachable(index + 1, target - part):
                return True
        return False

    for e in survivors:
        if reachable(0, common + e):
            raise ValueError(f'N={n}: smaller realizable signed numerator {e}')
    return len(survivors)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tables', nargs='+')
    args = parser.parse_args()
    for path in args.tables:
        with open(path) as src:
            for line in src:
                row = json.loads(line)
                count = verify(row)
                print(f"N={row['n']}  delta={row['delta']}  verified; residual targets={count}", flush=True)
