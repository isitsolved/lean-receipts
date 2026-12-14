"""Finite certificate for the proof in Posed5837.pdf. Python 3.9+, standard library.
Run with: python verify5837.py
All congruences are exact. No polynomial factorization package is used.
"""

PRIMES = [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79]
# Low coefficients first, leading coefficient 1 implicit. These are witnesses,
# not assumptions. root_powers verifies the relations that are needed.
POLYS = {
    4: [(-1,1),(1,3),(-1,3),(-1,6),(1,5),(1,8),(-1,16),(1,7),
        (-1,23),(-1,20),(1,12),(1,9)],
    6: [None,(2,0),(1,5),(7,0),(1,7),(5,0),(6,0),(1,12),
        (1,11),(29,0),(1,28),(23,0)],
    8: [(-1,0,1,0),(-1,1),(-1,0,3,0),(-1,0,6,0),(-1,4),(1,5),
        (-1,0,16,0),(1,3),(-1,0,23,0),(-1,0,20,0),(-1,9),(1,13)]
}

def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)

def val(n, p):
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v

def root_powers(L, p, A, G):
    """Find a primitive 2L-th root in (Z/p^A)[t]/G and check it."""
    m, f = p**A, len(G)
    one = (1,) + (0,)*(f-1)
    t = (0,1) + (0,)*(f-2)
    def mul(x,y):
        b = [0]*(2*f-1)
        for i,u in enumerate(x):
            for j,v in enumerate(y):
                b[i+j] += u*v
        for i in range(2*f-2, f-1, -1):
            for j,v in enumerate(G):
                b[i-f+j] -= b[i]*v
        return tuple(c % m for c in b[:f])
    z, n = one, p**(f*A)
    while n:
        if n & 1:
            z = mul(z, t)
        t = mul(t,t)
        n //= 2
    powers = [one]
    for _ in range(2*L):
        powers.append(mul(powers[-1],z))
    require(powers[L] == (m-1,)+(0,)*(f-1), "z^L != -1")
    if L == 6:
        require(all((a-b+c)%m == 0 for a,b,c in
                    zip(powers[4],powers[2],one)), "Phi_12 failed")
    require(powers[2*L] == one, "wrong root order")
    return powers

def orbit_traces(L, p, A, G):
    powers = root_powers(L,p,A,G)
    remaining = set(range(1,2*L,2))
    table = []
    while remaining:
        first = min(remaining)
        x, orbit = first, []
        while x in remaining:
            remaining.remove(x)
            orbit.append(x)
            x = x*p % (2*L)
        require(x == first, "not an orbit")
        row = []
        for j in range(2*L):
            trace = tuple(sum(b) % (p**A) for b in
                          zip(*(powers[x*j % (2*L)] for x in orbit)))
            require(not any(trace[1:]), "non-scalar orbit trace")
            row.append(trace[0])
        table.append(row)
    return table

def coefficients(L, p, j, M, limit):
    """Return [X^(Ej-1)](1-X)^(-1-j/L) modulo M for E=1,...,limit.
    The loop holds the unit part separately, including when a coefficient
    vanishes modulo M. Therefore no division by a nonunit occurs."""
    c, v = 1, 0
    out = [None]*(limit+1)
    for n in range(j*limit):
        if n:
            a, b = L*n+j, L*n
            u, w = val(a,p), val(b,p)
            v += u-w
            require(v >= 0, "coefficient not integral")
            c = c*(a//p**u)*pow(b//p**w,-1,M) % M
        if (n+1) % j == 0:
            out[(n+1)//j] = c*pow(p,v,M) % M
    return out

def check(L,p,H,A,G,limit=4095):
    M = p**A
    rows = orbit_traces(L,p,A,G)
    b = len(rows)
    sums = [[0]*(limit+1) for _ in rows]
    for j in range(1, 2*A+1):
        u = val(j,p)
        v = H*j-u
        if v >= A:
            continue
        factors = [(r[j % (2*L)] * p**v * pow(j//p**u,-1,M)) % M for r in rows]
        if not any(factors):
            continue
        cs = coefficients(L,p,j,p**(A-v),limit)
        for s,a in zip(sums,factors):
            if a:
                for E in range(2, limit+1):
                    s[E] = (s[E]+cs[E]*a) % M
    failures = []
    max_v = 0
    for E in range(2,limit+1):
        for mask in range(1,2**b-1):
            result = sum(s[E] for i,s in enumerate(sums) if mask >> i & 1) % M
            if not result:
                failures.append((E,mask))
            else:
                max_v = max(max_v,val(result,p))
    return b, (limit-1)*(2**b-2), max_v, failures

def main():
    require(PRIMES == [p for p in range(3,81,4)
                       if all(p%d for d in range(2,p))], "prime list")
    total = 0
    errors = 0
    print(" L    q    A  orbits   tests  max_v  failures")
    for L in (4,6,8):
        require(len(POLYS[L]) == len(PRIMES), "missing polynomial")
        for p,G in zip(PRIMES,POLYS[L]):
            if L%p == 0:
                continue
            H = 1
            while p**H < 81:
                A = (22 if p == 3 else 14)
                b,n,v,fail = check(L,p,H,A,G)
                total += n
                errors += len(fail)
                print(f"{L:2} {p**H:4} {A:4} {b:6} {n:8} {v:5} {len(fail):6}", flush=True)
                H += 1
    require(errors == 0 and total == 884304, "certificate failed")
    print("PASS. All",total,"necessary logarithmic congruences were ruled out.")
if __name__ == "__main__":
    main()
