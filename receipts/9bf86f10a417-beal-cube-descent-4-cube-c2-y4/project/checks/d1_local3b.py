"""Split case D = 1 mod 3: K_3 = Q_3 x Q_3, d = sqrt(D) in Z_3. Point P=(x,y) -> (y - d, y + d).
Record the unit classes (mod cubes) of points whose components have valuations divisible by 3."""
P = 3**10
def v3(n):
    v = 0
    while n % 3 == 0 and n: n //= 3; v += 1
    return v, n
def sqrtmod(n, k):  # n unit square mod 3, sqrt mod 3^k by Hensel
    y = 1 if n % 3 == 1 else None
    if y is None: return None
    m = 3
    while m < 3**k:
        m *= 3
        y = (y - (y*y - n) * pow(2*y, -1, m)) % m
    return y % 3**k
iscube = lambda u: u % 9 in (1, 8)
for D in (1, 4, 7):
    d = sqrtmod(D, 10)
    cls = set()
    for x in range(3**7):
        for xx in (x, x - 3**7):
            N = (xx**3 + D)
            if N == 0: continue
            v, u = v3(N)
            if v % 2 or v > 6 or u % 3 != 1: continue
            y = 3**(v//2) * sqrtmod(u % P, 8)
            for sy in (y, -y):
                a1, a2 = (sy - d) % P, (sy + d) % P
                v1, u1 = v3(a1); v2, u2 = v3(a2)
                if a1 == 0 or a2 == 0 or v1 > 6 or v2 > 6: continue
                if v1 % 3 or v2 % 3: continue
                cls.add((iscube(u1), iscube(u2), u1 % 9, u2 % 9))
    nontriv = [c for c in cls if not (c[0] and c[1])]
    print(f"D = {D} mod 9 (split): unit-type classes {sorted(set((c[2],c[3]) for c in cls))}; nontrivial present: {bool(nontriv)}")
