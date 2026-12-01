"""Count both signed nearest targets using the separately certified distances."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json
from math import lcm
from pathlib import Path


def prime_power_layers(n):
    layers = {}
    for p in range(2, n + 1):
        if any(p % d == 0 for d in range(2, int(p**0.5) + 1)):
            continue
        q = p
        while q <= n:
            layers[q] = p
            q *= p
    return layers


def count_targets(n, targets, cutoff=14):
    layers = prime_power_layers(n)
    groups = defaultdict(list)
    for d in range(1, n + 1):
        q = max((q for q in layers if d % q == 0), default=1)
        groups[q if q > cutoff else 1].append(d)
    modulus = lcm(*range(1, n + 1))
    states = []
    for target in targets:
        w = target * modulus
        states.append({int(w): 1} if w.denominator == 1 and w >= 0 else {})
    for q in sorted((q for q in layers if q > cutoff), reverse=True):
        p = layers[q]
        block = Counter({0: 1})
        for d in groups[q]:
            w = modulus // d
            shifted = {s + w: c for s, c in block.items()}
            block.update(shifted)
        by_residue = defaultdict(list)
        for w, count in block.items():
            by_residue[w % p].append((w, count))
        for i, current in enumerate(states):
            following = defaultdict(int)
            for s, count in current.items():
                for w, multiplicity in by_residue[s % p]:
                    if w <= s:
                        following[(s - w) // p] += count * multiplicity
            states[i] = following
        modulus //= p
    # Each coefficient is at most 2**len(core). Use base 256**width, so no carries occur.
    core = groups[1]
    assert all(modulus % d == 0 for d in core)
    if not any(states):
        return [0] * len(targets)
    top = max(s for current in states for s in current)
    width = len(core) // 8 + 1
    bits = 8 * width
    mask = (1 << (bits * (top + 1))) - 1
    poly = 1
    for d in core:
        shift = modulus // d
        if shift <= top:
            poly = (poly + (poly << (bits * shift))) & mask
    coeff = poly.to_bytes(width * (top + 1), 'little')
    return [sum(c * int.from_bytes(coeff[s*width:(s+1)*width], 'little') for s, c in cur.items()) for cur in states]


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--first', type=int, default=1)
    p.add_argument('--last', type=int, default=200)
    p.add_argument('--cutoff', type=int, default=14)
    args = p.parse_args()
    path = Path(__file__).with_name('minima-1-200.jsonl')
    for line in path.read_text().splitlines():
        row = json.loads(line)
        n = row['n']
        if args.first <= n <= args.last:
            delta = Fraction(row['delta'])
            assert abs(sum((Fraction(1,d) for d in row['witness']), Fraction())-1) == delta
            minus, plus = count_targets(n, [1-delta, 1+delta], args.cutoff)
            assert minus + plus > 0
            print(json.dumps(dict(n=n, delta=str(delta), below=minus, above=plus)), flush=True)


if __name__ == '__main__':
    main()
