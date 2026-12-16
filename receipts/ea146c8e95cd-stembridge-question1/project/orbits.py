"""Finite check for Liao, arXiv:2403.10577, Question 1. Python 3, stdlib.
Compare cyclic orbits by their entire sequence of statistics, up to rotation.
Code markings are counted by rank. The action fixes these ranks.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial
import sys


def codes(n):
    for m in range(n // 2 + 1):
        def visit(w, counts, need):
            if need > n - len(w):
                return
            if len(w) == n:
                for marks in product(*(range(1, c) for c in counts[1:])):
                    yield w, sum(marks)
                return
            for x in range(m + 1):
                change = int(x > 0 and counts[x] < 2)
                counts[x] += 1
                yield from visit(w + (x,), counts, need - change)
                counts[x] -= 1
        yield from visit((), [0] * (m + 1), 2 * m)


def desc(w):
    return tuple(i for i in range(1, len(w)) if w[i-1] > w[i])


def signature(w, perm, ind=None):
    n = len(w)
    initial = w
    trace = []
    while True:
        if perm:
            marked = tuple(x - n if x > i else x for i, x in enumerate(w))
            trace.append((desc(marked), sum(x < 0 for x in marked),
                          sum(i == x for i, x in enumerate(w))))
            w = tuple((x + 1) % n for x in w[-1:] + w[:-1])
        else:
            trace.append((desc(w), ind, w.count(0)))
            w = w[-1:] + w[:-1]
        if w == initial:
            break
        if w < initial:
            return None  # Only the least object in an orbit contributes.
    return min(tuple(trace[i:] + trace[:i]) for i in range(len(trace)))


def check(n):
    a = Counter(signature(w, True) for w in permutations(range(n)))
    b = Counter(signature(w, False, j) for w, j in codes(n))
    for c in (a, b):
        c.pop(None, None)
        assert sum(len(k)*v for k, v in c.items()) == factorial(n)
    assert a == b, (n, (a-b).most_common(1), (b-a).most_common(1))
    print(n, factorial(n), sum(a.values()), len(a), 'OK', flush=True)


if __name__ == '__main__':
    print('n objects_per_side orbits_per_side distinct_signatures status')
    for n in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 9):
        check(n)

