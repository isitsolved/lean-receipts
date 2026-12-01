"""Exact finite reciprocal-sum minima, using disjoint prime blocks and integer bit sets."""
import argparse
import json
import math
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


SEED = [8, 9, 12, 13, 18, 19, 25, 26, 28, 29, 30, 32, 35, 36, 37,
        41, 43, 44, 49, 52, 53, 55, 56, 58, 60]


def primes_after_seven(n):
    return [p for p in range(11, n + 1)
            if all(p % k for k in range(2, math.isqrt(p) + 1))]


def block_residues(block, common, modulus):
    options = [(0, ())]
    for d in block:
        options += [(value + common // d, used + (d,)) for value, used in options]
    table = defaultdict(list)
    for value, used in options:
        table[value % modulus].append((value, used))
    return table


def exact(n, seed):
    if not 1 <= n < 143:
        raise ValueError('This partition requires N < 11 times 13.')
    common = math.lcm(*range(1, n + 1))
    primes = primes_after_seven(n)
    smooth = [d for d in range(1, n + 1) if all(d % p for p in primes)]
    base = math.lcm(*smooth)
    prefix = [1]
    for d in smooth:
        prefix.append(prefix[-1] | (prefix[-1] << (base // d)))
    bits = prefix[-1].to_bytes((prefix[-1].bit_length() + 7) // 8, 'little')
    scale = common // base
    groups = []
    for p in primes:
        modulus = p
        while modulus * p <= n:
            modulus *= p
        groups.append((modulus, block_residues(range(p, n + 1, p), common, modulus)))
    assert math.prod(m for m, _ in groups) == scale
    groups.sort(key=lambda g: Fraction(len(g[1]), g[0]))
    assert len(seed) == len(set(seed)) and all(1 <= d <= n for d in seed)
    best = abs(sum(common // d for d in seed) - common)
    if not best:
        raise ValueError('The initial witness must have nonzero error.')
    initial = best
    witness = list(seed)
    wheel_plan = []
    period = 1
    used = 0
    wheel_size = 1
    while used < len(groups) and period < 2 * best:
        modulus, table = groups[used]
        wheel_plan.append((period, modulus, pow(period, -1, modulus), tuple(table)))
        period *= modulus
        wheel_size *= len(table)
        used += 1

    def wheel(index, residue):
        if index == len(wheel_plan):
            yield residue
            return
        stride, modulus, inv, residues = wheel_plan[index]
        for local in residues:
            combined = residue + stride * (((local - residue) * inv) % modulus)
            yield from wheel(index + 1, combined)

    def lift(index, target, chosen, options):
        if target < 0:
            return None
        if index < len(options):
            for value, denoms in options[index]:
                result = lift(index + 1, target - value, chosen + denoms, options)
                if result is not None:
                    return result
            return None
        k, rem = divmod(target, scale)
        if rem or k // 8 >= len(bits) or not (bits[k // 8] >> (k % 8)) & 1:
            return None
        answer = list(chosen)
        for i in reversed(range(len(smooth))):
            if not ((prefix[i] >> k) & 1):
                answer.append(smooth[i])
                k -= base // smooth[i]
        assert k == 0
        return sorted(answer)

    candidates = []
    for r in wheel(0, 0):
        for e in range((r + initial - 1) % period - (initial - 1), initial, period):
            if e and all(e % m in t for m, t in groups[used:]):
                candidates.append(e)
    for e in sorted(candidates, key=abs):
        if abs(e) >= best:
            break
        options = [t[e % m] for m, t in groups]
        selected = lift(0, common + e, (), options)
        if selected is not None:
            best, witness = abs(e), selected
            break
    delta = Fraction(best, common)
    difference = sum((Fraction(1, d) for d in witness), Fraction()) - 1
    assert abs(difference) == delta
    return dict(n=n, delta=str(delta), signed_error=str(difference), witness=witness,
                start_numerator=initial, numerator=best, common=common,
                wheel_classes=wheel_size, possible_smaller_signed_errors=len(candidates))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('first', type=int)
    parser.add_argument('last', type=int)
    parser.add_argument('--seed', type=Path, help='JSON list of denominators')
    args = parser.parse_args()
    witness = json.loads(args.seed.read_text()) if args.seed else SEED
    for n in range(args.first, args.last + 1):
        row = exact(n, witness)
        print(json.dumps(row), flush=True)
        witness = row['witness']
