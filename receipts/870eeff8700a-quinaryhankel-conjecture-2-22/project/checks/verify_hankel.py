"""Standalone arithmetic checks for the five-step Jacobi model. Python >= 3.10.
This file tests the proof. It is not required by the Lean development.
"""
from random import Random

def convolution(rho, length):
    # Truncated product, explicitly multiplying finite factors.
    g = [1] + [0] * (length - 1)
    step = 1
    while step < length:
        t = [0] * length
        for i, c in enumerate(rho):
            j = i * step
            if j >= length:
                break
            if c:
                for k in range(length - j):
                    t[k+j] += c * g[k]
        g = t
        step *= 5
    return g

def minors(g, n):
    # Fraction-free elimination. The successive pivots are the leading minors.
    a = [[g[i+j+1] for j in range(n)] for i in range(n)]
    prev = 1
    for k in range(n):
        h = a[k][k]
        yield h
        assert h
        for j in range(k+1, n):
            for i in range(k+1, j+1):
                q, r = divmod(h*a[i][j] - a[i][k]*a[k][j], prev)
                assert r == 0
                a[j][i] = a[i][j] = q
        prev = h

def bit(i):
    # Nonnegative base-five expansion, least significant digit different from 2.
    while i % 5 == 2:
        i //= 5
    return int(i % 5 > 2)

def diagonal(i):
    return bit(i-1)-bit(i) if i else -3

def continuants(n):
    x, y = 1, -3
    yield x
    yield y
    for k in range(1, n):
        x, y = y, (diagonal(k)*y + (1 if k > 1 else 2)*x) % 4
        yield y

def rhs(n, d):
    return (1 << (n-1)) * (-1 if n % 4 in (2, 3) else 1) * d[n]

def check(n, rho, d, positive=True):
    g = convolution(rho, 2*n)
    for k, a in enumerate(minors(g, n), 1):
        if (a - rhs(k, d)) % (1 << (k+1)):
            assert not positive
            return k
        assert a % (1 << (k-1)) == 0 and a % (1 << (k+1)) != 0
    assert positive
    return n

def main():
    assert __debug__
    n = 1000000
    d = list(continuants(n))
    assert all(x % 4 for x in d)
    m = set()
    for k in range(1, n//5):
        e = bit(k)
        x, y = d[k] % 4, d[k+1]
        m.add((e,x,y))
        assert ((x+y) if e else (x-y)) % 4
        v = [x,(x+y)%4,x,y,x,y] if e else [x,y,x,y,(x-y)%4,y]
        assert d[5*k:5*k+6] == v
    assert len(m) == 12
    print('Continuant recurrence and all 12 states checked through', n)
    w = [1,-3,-1,1,1]
    print('Exact direct leading minors of the basic example through',check(96,w,d))
    rng = Random(2222)
    for j in range(36):
        rho = w + [0] * (j*2)
        for i in range(1, len(rho)):
            rho[i] += 8 * rng.randint(-11,11)
        check(47, rho, d)
    print('36 integer perturbations, including high degrees, orders 1 through 47')
    t = [1,1,-1,1,1]
    print('Modulo-four-only control first differs at order', check(16,t,d,False))
    print('Passed')
if __name__ == '__main__':
    main()
