"""Check Baker's explicit inequality c < (6/5) N (log N)^w / w! for all coprime a + b = c, a <= b, c <= CMAX."""
import math, sys
CMAX = int(sys.argv[1])
spf = list(range(CMAX + 1))
for i in range(2, int(CMAX ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, CMAX + 1, i):
            if spf[j] == j:
                spf[j] = i
def primes_of(n):
    s = set()
    while n > 1:
        p = spf[n]; s.add(p)
        while n % p == 0: n //= p
    return s
fails, worst = [], (0, None)
for c in range(3, CMAX + 1):
    pc = primes_of(c)
    for a in range(1, c // 2 + 1):
        if math.gcd(a, c) != 1: continue
        b = c - a
        P = pc | primes_of(a) | primes_of(b)
        N = math.prod(P); w = len(P)
        bound = 1.2 * N * math.log(N) ** w / math.factorial(w)
        ratio = c / bound
        if ratio > worst[0]: worst = (ratio, (a, b, c, N, w))
        if c >= bound: fails.append((a, b, c))
print("CMAX", CMAX, "failures:", fails[:10], "count", len(fails))
print("largest c/bound:", worst)
