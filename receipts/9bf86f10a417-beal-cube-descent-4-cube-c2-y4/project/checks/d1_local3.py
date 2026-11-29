"""Local image at 3 of the phi-descent map P -> y - sqrt(D) for E_D: y^2 = x^3 + D, D a 3-adic unit.
Classes in G = ((Z/9)[s]/(s^2 - D))^* modulo cubes (3 unramified, so a unit is a 3-adic cube iff it is a cube mod 9)."""
M = 9
def mul(a, b, D): return ((a[0]*b[0] + a[1]*b[1]*D) % M, (a[0]*b[1] + a[1]*b[0]) % M)
def pw(a, e, D):
    r = (1, 0)
    for _ in range(e): r = mul(r, a, D)
    return r
def units(D): return [(x, y) for x in range(M) for y in range(M) if (x*x - D*y*y) % 3 != 0]
def cubes(D): return {pw(u, 3, D) for u in units(D)}
def v3(n):
    v = 0
    while n % 3 == 0 and n: n //= 3; v += 1
    return v, n
def sqrt_mod9(n):  # n unit, square mod 3 -> some y with y^2 = n mod 9
    for y in range(9):
        if (y*y - n) % 9 == 0: return y
    return None
res = {}
for D in (1, 2, 4, 5, 7, 8):
    C3 = cubes(D)
    classes = set()
    for x in range(3**6):
        N = (x**3 + D) % 3**6
        if N == 0: continue
        v, u = v3(N)
        if v % 2 or v > 4 or u % 3 != 1: continue
        y0 = sqrt_mod9(u % 9)
        y = (3**(v//2) * y0) % 9
        for sy in (y, (-y) % 9):
            a = (sy % 9, (-1) % 9)       # y - sqrt(D)
            # class: smallest representative of a*C3
            classes.add(min(mul(a, c, D) for c in C3))
    nontriv = [c for c in classes if c not in C3]
    res[D] = len(classes)
    print(f"D = {D} mod 9: number of local classes hit by points = {len(classes)} (trivial class only: {len(nontriv) == 0})")
