from fractions import Fraction
from math import gcd, lcm, prod

fib = [0, 1]
for _ in range(103):
    fib.append(fib[-1] + fib[-2])

for k in range(1, 5):
    total = Fraction(0)
    for n in range(1, 97):
        total += Fraction(1, fib[n] ** k)
        half = lcm(*fib[1 : n // 2 + 1]) ** k
        assert lcm(total.denominator, half) == lcm(*fib[1 : n + 1]) ** k
    for m in range(8):
        cap = lcm(*fib[1 : m + 1]) ** (k * (m + 1))
        for a in range(1, 97):
            terms = [f**k for f in fib[a : a + m + 1]]
            full = prod(terms)
            numerator = sum(full // d for d in terms)
            loss = gcd(full, numerator)
            den = sum(Fraction(1, d) for d in terms).denominator
            assert loss * den == full
            assert loss == gcd(cap, gcd(full, numerator))
            if m == 3:
                assert loss == (2**k if a % 3 == 0 else 1)
            if (a, m, k) == (15, 5, 1):
                assert loss == 150

print("Verified 384 prefixes and 3072 windows exactly.")
