"""Verify a sparse-family certificate using seven bitsets of 78 positions per word."""
import json
from pathlib import Path

cert = json.loads(Path('sparse-certificate.json').read_text())
loads = [[0] * (78 - 3*d) for d in range(1, 26)]
mass = 0
for word, weight in cert['words']:
    assert len(word) == 78 and set(word) <= set('0123456') and type(weight) is int and weight > 0
    mass += weight
    colours = [sum(1 << i for i,c in enumerate(word) if c == str(j)) for j in range(7)]
    for d, counts in enumerate(loads, start=1):
        failing = 0
        for a in range(7):
            for b in range(a+1, 7):
                inside = colours[a] | colours[b]
                failing |= inside & (inside >> d) & (inside >> (2*d)) & (inside >> (3*d))
        while failing:
            bit = failing & -failing
            counts[bit.bit_length()-1] += weight
            failing ^= bit
cap = max(map(max, loads))
assert sum(map(len, loads)) == 975
assert (mass, cap) == (cert['numerator'], cert['denominator'])
assert (mass-1)//cap + 1 == cert['lower_bound']
print(f'Bitset check passed for all 975 rows. Threshold {(mass-1)//cap}.')
