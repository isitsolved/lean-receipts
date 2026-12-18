"""Direct checks of the reductions and character sums in Review.md."""
from collections import Counter

p = 43
assert {x for x in range(p) if (x*x - x + 2) % p == 0} == {19, 25}
assert {x for x in range(p) if (4*x*x + 3*x + 1) % p == 0} == {15, 38}
logs = {pow(4, i, p): i for i in range(7)}
assert len(logs) == 7 and pow(4, 7, p) == 1

for w, z, constant, counts, trace, delta in [
    (15, 38, 27, (6, 9, 3, 5, 5, 3, 9), (2, -4, -5), (10, 10, 11)),
    (38, 15, 22, (6, 6, 3, 8, 8, 3, 6), (5, 2, -8), (0, 6, 9)),
]:
    def f(t):
        return ((t-19)*pow(t-25, -1, p)*pow((t-w)*pow(t-z, -1, p), 2, p)) % p

    assert pow(f(1), 3, p) == constant
    counter = Counter([logs[pow(constant, 6, p)]])  # infinity
    for t in range(p):
        if t not in (19, 25, w, z):
            counter[logs[pow(constant * f(t), 6, p)]] += 1
    assert tuple(counter[j] for j in range(7)) == counts
    n0, n1, n2, n3, m3, m2, m1 = counts
    assert (n3, n2, n1) == (m3, m2, m1)
    assert (n3-n2, n3-n1, -n0+2*n2-n3) == trace
    a, b, c = trace
    for q in (13, 43):
        roots = [x for x in range(q) if (x**3+x**2-2*x-1) % q == 0]
        assert len(roots) == 3
        values = [(a*x**2+b*x+c) % q for x in roots]
        assert any(values)
        if q == 13:
            assert roots == [7, 8, 10]
            assert tuple((v*v-172) % q for v in values) == delta
            assert {1, 12} <= {pow(v, 6, q) for v in delta}
    print(w, z, constant, counts, trace, delta)
