"""Direct 3-adic computation for alpha = B^2 + Y sqrt(C), Y = C^((n-1)/2), C a 3-adic unit.
For each C mod 9 and n mod 12 (odd), over B mod 3^8 with N(alpha) = B^4 - C^n = +-(cube) 3-adically,
record whether alpha is always a 3-adic cube (unit classes are determined mod 9; 3 is unramified)."""
K = 8
P = 3**K
def v3(n):
    v = 0
    while n % 3 == 0 and n: n //= 3; v += 1
    return v, n
def sqrtmod(n, k):
    if n % 3 != 1: return None
    y, m = 1, 3
    while m < 3**k:
        m *= 3
        y = (y - (y*y - n) * pow(2*y, -1, m)) % m
    return y % 3**k
def iscube_int(u): return u % 9 in (1, 8)
M = 9
def mul(a, b, D): return ((a[0]*b[0] + a[1]*b[1]*D) % M, (a[0]*b[1] + a[1]*b[0]) % M)
def pw(a, e, D):
    r = (1, 0)
    for _ in range(e): r = mul(r, a, D)
    return r
cubes_inert = {}
out = {}
for C in (1, 2, 4, 5, 7, 8):
    if C % 3 == 2:
        cubes_inert[C] = {pw((x, y), 3, C) for x in range(9) for y in range(9) if (x*x - C*y*y) % 3}
    for nm in range(1, 12, 2):
        n = nm + 24  # representative exponent with the right residue mod 12, large enough
        Y = pow(C, (n - 1) // 2, P); Cn = pow(C, n, P)
        always = True; seen = 0
        for B in range(P):
            N = (B**4 - Cn) % P
            if N == 0: continue
            vN, uN = v3(N)
            if vN % 3 or vN > 5: continue
            if not (uN % 9 in (1, 8)): continue        # N = +-cube 3-adically (unit part a cube)
            if C % 3 == 1:
                d = sqrtmod(C, K)
                a1, a2 = (B*B + Y*d) % P, (B*B - Y*d) % P
                v1, u1 = v3(a1); v2, u2 = v3(a2)
                if v1 % 3 or v2 % 3: continue
                seen += 1
                if not (iscube_int(u1) and iscube_int(u2)): always = False; break
            else:
                a = ((B*B) % 9, Y % 9)
                seen += 1
                if a not in cubes_inert[C]: always = False; break
        out[(C, nm)] = always
        print(f"C = {C} mod 9, n = {nm} mod 12: alpha always a 3-adic cube: {always} (cases seen {seen})")
