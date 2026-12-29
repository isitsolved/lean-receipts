"""Exact polynomial checks for the short proofs of (2) and (5)."""

import sympy as s
if not __debug__: raise SystemExit("Use Python without -O for assertion checks.")

a, b, i, j, k, m, t, p, q, r, u, v, z = s.symbols("a b i j k m t p q r u v z")

def positive(name, expr, substitutions, variables):
    top, bottom = s.cancel(expr).as_numer_denom()
    for step in substitutions:
        top = top.subs(step, simultaneous=True)
    poly = s.Poly(top, *variables, domain=s.ZZ)
    assert all(c > 0 for c in poly.coeffs())
    print(name, len(poly.terms()), "positive terms, denominator", s.factor(bottom), flush=True)

n = a+b

def down(i):
    return (b+1)*(a-i)/(a*(b+1-i))

def up(i):
    return (a+1)*(b-i)/(b*(a+1-i))

def shift(i):
    return i*(n-2*i+2)*(n-2*i+1)/((n-i+1)*(a-i+1)*(b-i+1))

gap = 2-down(i)*up(j)-down(j)*up(i)-(b+1)*(
    (j-i+1)*shift(i)+(i-j+1)*shift(j))/(a*(n-i-j+2))
e, g = b+1-j, b+1-i
L, M, T, S = n-i-j+1, n-i, n-j+1, n+1
A = s.cancel(gap*a*e*b*g*(L+1)*T*(M+1)/S)
positive("weighted gap", A-2*(j-i)**2*(b+1)*e*g*(M+1),
         [{b:j+q+r, a:j+q}, {j:i+p}], (i,p,q,r))

def C(k,m):
    return k*(k+2*m-1)/(m*(k+1))

def E(k):
    return (t+k)/(t+k-2)

def R(k,m):
    return (k+1)**2/(k*(k+2))*(k+2*m)/(k+2*m-1)*(1-s.Rational(2,5)/t)

H = C(k+1,m-1)
K = R(k-1,m)*E(k+1)/(E(k)*R(k,m))
subs = [{t:3*(k+m)-5+z}, {k:u+2,m:v+2}]
positive("quadratic leading coefficient", K-1, subs, (u,v,z))
positive("quadratic base value", K*(H-R(k,m))*(H-1/R(k+1,m-1))-(H-1)**2,
         subs, (u,v,z))
