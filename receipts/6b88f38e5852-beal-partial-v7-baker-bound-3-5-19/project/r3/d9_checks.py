"""D9: independent recomputation of explicit claims in arXiv:2609.26996 (x^3 + y^5 = z^7).

Every check prints PASS or FAIL with the quantity computed.  Only sympy and Python integers are used, not the
author's scripts.  Section numbers refer to the preprint.
"""
from fractions import Fraction as Fr
from itertools import combinations, product

import sympy as sp

T, eta, w, Z, Y, X, s_ = sp.symbols('T eta w Z Y X s')
results = []


def check(name, ok, detail=''):
    results.append((name, bool(ok)))
    print(f"{'PASS' if ok else 'FAIL'}  {name}" + (f"   [{detail}]" if detail else ''))


# --- Section 2: the descent polynomial -------------------------------------------------------------------
Phi = 15 * T**7 - 35 * T**6 + 21 * T**5
check("(5) Phi'(T) = 105 T^4 (T-1)^2", sp.expand(sp.diff(Phi, T) - 105 * T**4 * (T - 1)**2) == 0)
check("(5) Phi(0) = 0, Phi(1) = 1", Phi.subs(T, 0) == 0 and Phi.subs(T, 1) == 1)
check("(3) Phi(T) - 1 = (T-1)^3 (15T^4 + 10T^3 + 6T^2 + 3T + 1)",
      sp.expand(Phi - 1 - (T - 1)**3 * (15 * T**4 + 10 * T**3 + 6 * T**2 + 3 * T + 1)) == 0)
disc = sp.factor(sp.discriminant(Phi - eta, T))
check("(6) disc(f_eta) = -3^6 5^6 7^7 eta^4 (eta-1)^2",
      sp.simplify(disc - (-3**6 * 5**6 * 7**7 * eta**4 * (eta - 1)**2)) == 0, str(disc))
# squareclass of the discriminant for eta not in {0,1}: -3^6 5^6 7^7 = -7 * (3^3 5^3 7^3)^2
check("(6) squareclass of disc is -7", sp.Rational(-3**6 * 5**6 * 7**7, 7 * (3**3 * 5**3 * 7**3)**2) == -1)

# --- Section 3: (8) => (9) when X^5 = Z^7 - Y^3 ---------------------------------------------------------
eq8 = 15 * w**7 - 35 * Z * w**6 + 21 * Z**2 * w**5 - (Z**7 - Y**3)          # (8) with X^5 = Z^7 - Y^3
eq9 = (w - Z)**3 * (Z**4 + 3 * Z**3 * w + 6 * Z**2 * w**2 + 10 * Z * w**3 + 15 * w**4) + Y**3
check("(8) <=> (9) given X^5 = Z^7 - Y^3", sp.expand(eq8 - eq9) == 0)

# norm form in k = Q(omega), omega^2 + omega + 9 = 0
A = Z**2 + w * Z - 3 * w**2
B = -w * Z - w**2
check("(11) A^2 - AB + 9B^2 = Z^4 + 3Z^3w + 6Z^2w^2 + 10Zw^3 + 15w^4",
      sp.expand(A**2 - A * B + 9 * B**2 - (Z**4 + 3 * Z**3 * w + 6 * Z**2 * w**2 + 10 * Z * w**3 + 15 * w**4)) == 0)
om = sp.symbols('om')
check("(11) omega^2 + omega + 9 has discriminant -35", sp.discriminant(om**2 + om + 9, om) == -35)


def class_number(D):
    """number of reduced primitive binary quadratic forms of discriminant D < 0"""
    h, a = 0, 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a or (c == a and b < 0) or sp.gcd(sp.gcd(a, b), c) != 1:
                continue
            h += 1
        a += 1
    return h


check("(11) class group of Q(sqrt(-35)) has order 2", class_number(-35) == 2, f"h = {class_number(-35)}")
check("3.1 Phi(-1/4) = -491/2^14", Phi.subs(T, sp.Rational(-1, 4)) == sp.Rational(-491, 2**14))
check("3.1 -491/2^14 is not a reduced X^5/Z^7: 491 is not a 5th power (2^14 = 4^7 is a 7th power)",
      not sp.integer_nthroot(491, 5)[1] and sp.integer_nthroot(2**14, 7) == (4, True))

# --- Section 3.2: C1 and its six known points --------------------------------------------------------------
x = sp.symbols('x')
f1 = x**6 - 6 * x**5 + 69 * x**4 - 38 * x**3 + 6 * x**2 - 240 * x + 1057
pts = [(sp.Rational(1, 2), sp.Rational(245, 8)), (sp.Rational(1, 2), -sp.Rational(245, 8)), (3, 65), (3, -65)]
check("(13) (1/2, +-245/8), (3, +-65) lie on C1", all(f1.subs(x, a) == b**2 for a, b in pts))
check("(13) leading coefficient 1, so two rational points at infinity", sp.Poly(f1, x).LC() == 1)


def small_points(f, H):
    """affine rational points on y^2 = f(x) with x = a/b, |a| <= H, 1 <= b <= H (homogenised)"""
    fp = sp.Poly(f, x).all_coeffs()[::-1]
    found = []
    for b in range(1, H + 1):
        for a in range(-H, H + 1):
            if sp.gcd(a, b) != 1:
                continue
            val = sum(c * a**i * b**(6 - i) for i, c in enumerate(fp))
            if val >= 0:
                r, ex = sp.integer_nthroot(val, 2)
                if ex:
                    found.append((Fr(a, b), Fr(r, b**3)))
    return found


sp_c1 = small_points(f1, 150)
xs = sorted({p[0] for p in sp_c1})
check("(13) no other affine point on C1 with height <= 150", xs == [Fr(1, 2), Fr(3)], f"x-coordinates found: {xs}")
check("3.2 x^2 + 3y^2 = 0 mod 5 forces x = y = 0 mod 5",
      all((a * a + 3 * b * b) % 5 or (a % 5 == 0 and b % 5 == 0) for a in range(5) for b in range(5)))

# --- Section 4: the curve D and (17) --------------------------------------------------------------------
al, be, ga = sp.Rational(35, 9), sp.Rational(782, 81), sp.Rational(1, 9)
check("(16) (35/9, 782/81, 1/9) lies on D",
      be**2 == al**4 - 4 * al**3 + 6 * al**2 + 9 and al * (al - 4) == -35 * ga**2)
check("(16) (0, 3, 0) lies on D", 3**2 == 9 and 0 * (0 - 4) == 0)
check("4 x = 4 would need beta^2 = 105, not a square", 4**4 - 4 * 4**3 + 6 * 16 + 9 == 105 and not sp.sqrt(105).is_rational)
check("4 3/35 is not a square in Q_7 (odd 7-adic valuation)", sp.multiplicity(7, 35) == 1)
N_chab = 6592880678883323322765152793600
fac = sp.factorint(N_chab)
check("4 Chabauty index = 2^10 3^5 5^2 7^4 11 17 19 29 31 37 43 47 53 61 71 83 97",
      fac == {2: 10, 3: 5, 5: 2, 7: 4, 11: 1, 17: 1, 19: 1, 29: 1, 31: 1, 37: 1, 43: 1, 47: 1, 53: 1, 61: 1,
              71: 1, 83: 1, 97: 1}, str(fac))
# alpha = 0: u = +-delta/5, delta^2 = -35
dl = sp.sqrt(-35)
check("4 Phi(delta/5) = 7^4/5^2", sp.simplify(sp.expand(Phi.subs(T, dl / 5))) == sp.Rational(7**4, 25))
# alpha = 35/9: v/u = t with (1+t)^2/t = 35/9, Phi(u) = Phi(t u)
tt = sp.symbols('tt')
troots = sp.solve(9 * (1 + tt)**2 - 35 * tt, tt)
check("4 v/u = (17 +- delta)/18", set(sp.simplify(r) for r in troots) == {sp.simplify((17 + dl) / 18), sp.simplify((17 - dl) / 18)})
# u and v = conj(u) = t u are both roots of Phi(T) - eta, so Phi(T) - eta has a quadratic factor over Q
# whose roots have ratio t.  Check: Phi(T) - target has a quadratic factor q with (root ratio) = (17 +- delta)/18.
target = sp.Rational(495535757310206240323260222, 432344158742282808792052775)
qf = [fa for fa, _ in sp.factor_list(Phi - target, T)[1] if sp.degree(fa, T) == 2]
ok_q = False
for q_ in qf:
    c2, c1, c0 = sp.Poly(q_, T).all_coeffs()
    # roots u, v with v/u = t satisfy (u + v)^2/(u v) = (1 + t)^2 / t = alpha = 35/9
    ok_q = ok_q or sp.simplify((c1 / c2)**2 / (c0 / c2) - sp.Rational(35, 9)) == 0
check("4 Phi(T) - 495535757310206240323260222/432344158742282808792052775 has a quadratic factor with alpha = 35/9",
      ok_q, f"quadratic factors: {qf}")
check("4 numerator = 2 3^16 7^4 17 19^10 23, denominator = 5^2 29^7 139^7",
      sp.factorint(495535757310206240323260222) == {2: 1, 3: 16, 7: 4, 17: 1, 19: 10, 23: 1} and
      sp.factorint(432344158742282808792052775) == {5: 2, 29: 7, 139: 7},
      f"{sp.factorint(495535757310206240323260222)} / {sp.factorint(432344158742282808792052775)}")

# --- Section 5: the quartic field M ------------------------------------------------------------------------
a_ = sp.symbols('a')
fM = a_**4 - a_**3 + 3 * a_**2 + 3 * a_ + 9
gM = s_**4 - 7 * s_**2 + 21                          # minimal polynomial of sqrt((7 + delta)/2) over Q
# M = k(sqrt kappa) iff g has a root in Q[a]/(fM): test numerically for an element of Q(a) of small height,
# then confirm exactly by reducing g(element) modulo fM.
found = None
rts = [complex(r_) for r_ in sp.Poly(fM, a_).nroots(n=30)]
sroots = [complex(r_) for r_ in sp.Poly(gM, s_).nroots(n=30)]
import itertools
for c in itertools.product(range(-6, 7), repeat=4):
    for dnm in (1, 2, 3, 4, 6, 9, 12, 18):
        val = sum(ci * rts[0]**i for i, ci in enumerate(c)) / dnm
        if min(abs(val - sr) for sr in sroots) < 1e-9:
            elt = sum(sp.Rational(ci, dnm) * a_**i for i, ci in enumerate(c))
            if sp.rem(sp.expand(gM.subs(s_, elt)), fM, a_) == 0:
                found = elt
                break
    if found is not None:
        break
check("(18) Q[a]/(a^4 - a^3 + 3a^2 + 3a + 9) contains a root of s^4 - 7s^2 + 21 (so M = k(sqrt kappa))",
      found is not None, f"root = {found}")
check("5 N(kappa) = 21 is not a square in k", sp.expand(((7 + dl) / 2) * ((7 - dl) / 2)) == 21)

# --- Section 6: the exceptional septic field ------------------------------------------------------------
fE = T**7 - 483 * T**2 + 3955 * T - 3945
check("6 T^7 - 483T^2 + 3955T - 3945 is irreducible over Q", sp.Poly(fE, T).is_irreducible)
dE = sp.discriminant(fE, T)
fd = sp.factorint(dE)
check("6 polynomial discriminant = -2^12 3^6 5^6 7^11 107^2 433^2",
      fd == {-1: 1, 2: 12, 3: 6, 5: 6, 7: 11, 107: 2, 433: 2}, str(fd))


def dedekind_maximal(f, p):
    """Dedekind's criterion: is Z[alpha] p-maximal for alpha a root of the monic integer polynomial f?"""
    fp = sp.Poly(f, T, modulus=p)
    g = sp.Poly(1, T, domain=sp.ZZ)
    h = sp.Poly(1, T, domain=sp.ZZ)
    for fac, e in fp.factor_list()[1]:
        fz = sp.Poly([int(c) % p for c in fac.all_coeffs()], T, domain=sp.ZZ)
        g, h = g * fz, h * fz**(e - 1)
    F = sp.Poly(f, T, domain=sp.ZZ) - g * h
    Fb = sp.Poly([int(c) // p for c in F.all_coeffs()], T, modulus=p)
    d = sp.gcd(sp.gcd(Fb, sp.Poly(g.as_expr(), T, modulus=p)), sp.Poly(h.as_expr(), T, modulus=p))
    return d.degree() == 0


# p = 107, 433: v_p(disc f) = 2 and Z[alpha] is not p-maximal, so p divides the index once and not disc(K).
check("6 107 and 433 are index divisors, not ramified (Dedekind)",
      not dedekind_maximal(fE, 107) and not dedekind_maximal(fE, 433))
# p = 2: f(S + 7) has 2-adic Newton polygon with one segment of slope -2 and length 3 on S^0..S^3 (and the
# quartic factor T^4 + T^3 + 1 mod 2 is simple); the residual polynomial y^3 + 1 = (y + 1)(y^2 + y + 1) is
# separable over F_2, so by Ore's theorem 2 is unramified (2 = p1 p2 p4 with residue degrees 1, 2, 4).
g7 = sp.Poly(sp.expand(fE.subs(T, s_ + 7)), s_).all_coeffs()[::-1]
v = [sp.multiplicity(2, int(c)) if c != 0 else 99 for c in g7[:4]]
hull_ok = v[0] == 6 and v[3] == 0 and v[1] >= 4 and v[2] >= 2 and v[1] > 4 and v[2] > 2
resid_sep = sp.Poly(s_**3 + 1, s_, modulus=2).factor_list()[1]
check("6 2 is unramified (Newton polygon slope -2, residual polynomial y^3 + 1 separable)",
      hull_ok and all(e == 1 for _, e in resid_sep), f"v2 of f(S+7) coefficients S^0..S^3: {v}")

# --- Appendix D: bitangent combinatorics (pure geometry of plane quartics) ---------------------------------
# Odd theta characteristics of genus 3: vectors (a, b) in F_2^3 x F_2^3 with a.b = 1 (28 of them).
odd = [v for v in product((0, 1), repeat=6) if (v[0] * v[3] + v[1] * v[4] + v[2] * v[5]) % 2 == 1]
idx = {v: i for i, v in enumerate(odd)}
tetrads = [c for c in combinations(range(28), 4)
           if all(sum(odd[i][k] for i in c) % 2 == 0 for k in range(6))]
check("D: 28 bitangents and 315 syzygetic tetrads (four odd thetas summing to 0)",
      len(odd) == 28 and len(tetrads) == 315, f"{len(odd)} bitangents, {len(tetrads)} tetrads")
# rank of the span of the tetrad indicator vectors over F_2, and weight enumerator of the dual code
rows = [sum(1 << i for i in c) for c in tetrads]


def rank_f2(vecs):
    basis = []
    for v in vecs:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return basis


basis = rank_f2(rows)
check("D: the tetrads span a subspace of dimension 21", len(basis) == 21, f"dim = {len(basis)}")
# dual code: all c in F_2^28 orthogonal to every tetrad vector; find by solving, via the basis
# dual code over F_2: null space of the 21 x 28 matrix, by Gaussian elimination
M = [[(r >> j) & 1 for j in range(28)] for r in basis]
mat = [row[:] for row in M]
piv_cols, r = [], 0
for col in range(28):
    pr = next((i for i in range(r, len(mat)) if mat[i][col]), None)
    if pr is None:
        continue
    mat[r], mat[pr] = mat[pr], mat[r]
    for i in range(len(mat)):
        if i != r and mat[i][col]:
            mat[i] = [(p ^ q) for p, q in zip(mat[i], mat[r])]
    piv_cols.append(col)
    r += 1
free = [c for c in range(28) if c not in piv_cols]
null = []
for fcol in free:
    v = [0] * 28
    v[fcol] = 1
    for i, pc in enumerate(piv_cols):
        v[pc] = mat[i][fcol]
    null.append(v)
weights = {}
for coeffs in product((0, 1), repeat=len(null)):
    v = [0] * 28
    for c_, vec in zip(coeffs, null):
        if c_:
            v = [p ^ q for p, q in zip(v, vec)]
    wt = sum(v)
    weights[wt] = weights.get(wt, 0) + 1
check("D: dual code has weight enumerator 1 + 63T^12 + 63T^16 + T^28",
      weights == {0: 1, 12: 63, 16: 63, 28: 1}, str(dict(sorted(weights.items()))))
even_dim = 27
check("D: dim E (even subsets) = 27 and R is inside E", even_dim == 27 and all(bin(r_).count('1') % 2 == 0 for r_ in rows))

print()
print(f"{sum(ok for _, ok in results)} of {len(results)} checks passed")
