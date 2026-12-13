"""Recompute the finite part of the four-square classification.

Run python3 -I verify.py with Python >= 3.9. The optional --lean comparison
expects the extracted Lean project in this directory. No third-party imports.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import gcd, isqrt, lcm
from pathlib import Path
from collections import Counter
import argparse
import re

BASE = {
    1: (1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55),
    2: (5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31),
    3: (11, 14, 15, 23, 35, 47, 59, 71, 95),
    5: (79,),
}
LINES = [(1, 1, 2), (1, 1, -1), (-1, 2, 1), (-1, 2, -5), (2, -1, 1), (2, -1, -5)]


def check(test, detail):
    if not test:
        raise ArithmeticError(detail)


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * c * determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i, c in enumerate(rows[0]))


def solutions(*rows):
    matrix = [r[:-1] for r in rows]
    den = determinant(matrix)
    nums = [determinant([r[:i]+(r[-1],)+r[i+1:-1] for r in rows])
            for i in range(len(rows))]
    if den:
        yield tuple(Q(x, den) for x in nums)
    else:
        check(any(nums), ('consistent singular system', rows))


def jams(x, y):
    return any(a*x+b*y == c for a, b, c in LINES)


def reflect(x, y, z):
    s = Q(2, 3)*(x+y+z)
    return (s-x, s-y, s-z)


def roots(transform):
    roots_found = set()
    for u, v in zip(transform(0), transform(1)):
        check(u != v, ('constant coordinate', u))
        roots_found.update((s-u)/(v-u) for s in [-1, 1])
    return roots_found


def unit_rows():
    pairs = {(x, y) for (a, b, c), (d, e, f) in product(LINES, repeat=2)
             for x, y in solutions((-a, b, c), (-d, -e, f)) if y >= 0 and abs(x) != 1}
    one = {(1, x, y, z) for x, y in pairs for k, z in pairs if x == k and y <= z}
    two = {(1, x, y, z) for x, z in pairs for y, w in pairs
           if z == w and x <= y and jams(x, y)}
    three = {(1, x, y, z)
             for (a, b, c), (d, e, f), (g, h, i) in product(LINES, repeat=3)
             for x, y, z in solutions((a, b, 0, c), (d, 0, e, f), (0, g, h, i))
             if x <= y <= z and 1 not in map(abs, (x, y, z))}
    counts = tuple(map(len, (pairs, one, two, three)))
    check(counts == (14, 20, 12, 27), counts)
    yield (1, 0, 0, 0)
    yield from one | two | three
    zero = roots(lambda r: reflect(1, -1, r))
    nonzero = roots(lambda r: reflect(1, 1, r))
    check(zero == {0, 3, -3} and nonzero == {1, -2, 7}, (zero, nonzero))
    for x, y in product(set(map(abs, zero | nonzero)) - {1}, repeat=2):
        yield (1, 1, x, y)

    def again(r, sign):
        u, _, v = reflect(1, 1, r)
        return reflect(u, sign*u, -sign*v)

    first = roots(lambda r: again(r, -1))
    second = roots(lambda r: again(r, 1))
    check(first == {Q(-1, 2), Q(7, 4), -5, 13}, first)
    check(second == {4, Q(-1, 2), Q(1, 7), Q(-17, 7)}, second)
    for r in zero | nonzero | first | second:
        yield (1, 1, 1, r)


def multiple_rows():
    all_pairs = {p for (a, b, c), (d, e, f) in product(LINES, repeat=2)
                 for p in solutions((a, b, 3*c), (d, e, -3*f))}
    pairs = {(x, y) for x, y in all_pairs if 0 <= x <= abs(y)}
    check(len(all_pairs) == 24, all_pairs)
    check(pairs == {(1, -1), (1, 2), (1, 5), (1, -7),
                    (4, -7), (5, -5), (7, 11)}, pairs)
    absolute = {(x, abs(y)) for x, y in pairs}
    values = {abs(v) for p in all_pairs for v in p}
    triples = {(x, y, z) for x, y, z in combinations_with_replacement(sorted(values), 3)
               if {(x, y), (y, z), (x, z)} <= absolute}
    check(len(triples) == 6, triples)
    for x, y, z in triples:
        yield (3, x, y, z)
    for x, y in pairs:
        yield (3, x, y, 3)
        for v, sign in product(values | {3}, [-1, 1]):
            t = v*sign
            for z in (2*x+2*y-3*t, (3*t+x-2*y)/2, (3*t-2*x+y)/2):
                if z >= 0:
                    yield (3, x, y, z)


def normalized(rows):
    ans = set()
    for row in rows:
        den = lcm(*(x.denominator for x in row))
        shape = tuple(int(x*den) for x in row)
        check(gcd(*shape) == 1, shape)
        n = sum(x*x for x in shape)
        if n % 4:
            ans.add((shape[0], n))
    return ans


def permits(h, n):
    squares = [x*x for x in range(isqrt(n)+1) if x != h]
    sums = {x+y for x in squares for y in squares if x+y <= n}
    return any(n-s in sums for s in sums)


def check_lean(cases, failures):
    rows = set()
    for name in ('Units', 'UnitCases', 'Pairs', 'BandA', 'BandB', 'BandC', 'BandD'):
        source = Path(name+'.lean').read_text(encoding='utf-8')
        for match in re.findall(r'\.shape \(Or\.in[lr] hu\) (.*?) \(by omega\)', source):
            row = tuple(map(int, re.findall(r'-?\d+', match)))
            check(len(row) == 4, row)
            rows.add(row)
    mapped = normalized(rows)
    check(cases == mapped, ('Lean row difference', cases ^ mapped))
    source = Path('Candidates.lean').read_text(encoding='utf-8')
    candidate = {(int(a), int(n)) for a, ns in re.findall(
        r'def candidate(\d+) : List Nat := \[(.*?)\]', source) for n in re.findall(r'\d+', ns)}
    check(len(candidate) == 152 and cases <= candidate, candidate ^ cases)
    check({p for p in candidate if not permits(*p)} == failures, 'larger list')
    print('Lean comparison passed for all 110 used and 152 supplied candidate pairs.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    args = parser.parse_args()
    cases = normalized(unit_rows()) | normalized(multiple_rows())
    failures = {p for p in cases if not permits(*p)}
    expected = {(a, n) for a in BASE for n in BASE[a]}
    check(failures == expected, expected ^ failures)
    sizes = Counter(a for a, n in cases)
    check(sizes == {1: 26, 2: 17, 3: 35, 4: 4, 5: 3, 6: 25}, sizes)
    print('base  count  max_norm  failures')
    for a in sorted(sizes):
        print(a, sizes[a], max(n for b, n in cases if a == b),
              sorted(n for b, n in failures if b == a))
    print(len(cases), 'pairs,', len(failures), 'obstructions.')
    if args.lean:
        check_lean(cases, failures)


if __name__ == '__main__':
    main()
