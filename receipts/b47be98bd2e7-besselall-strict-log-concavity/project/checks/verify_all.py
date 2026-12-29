"""Exact checks for the supplement on Bessel rows, Python 3 with sympy."""
import sympy as s
if not __debug__: raise SystemExit("Use Python without -O for assertion checks.")
from functools import lru_cache
from time import perf_counter
tm=perf_counter()
a,b,i,j,k,m,t,u,v,z,X=s.symbols("a b i j k m t u v z X")
n=a+b
Q=s.Rational
def check(name,expr,subs,vars):
    p,q=s.fraction(s.cancel(expr))
    q=s.factor(q)
    for change in subs:p=p.subs(change,simultaneous=True)
    t=s.Poly(p,*vars,domain=s.ZZ)
    assert all(c>=0 for c in t.coeffs()),(name,[(d,c) for d,c in t.terms() if c<0][:4])
    print(name, "positive terms",len(t.terms()),"denominator",q,flush=True)

def D(i):return (b+1)*(a-i)/a/(b+1-i)
def U(i):return (a+1)*(b-i)/b/(a+1-i)
def W(i):return i*(n-2*i+2)*(n-2*i+1)/(n-i+1)/(a-i+1)/(b-i+1)
sl=2-D(i)*U(j)-D(j)*U(i)-(b+1)/a*((j-i+1)*W(i)+(i-j+1)*W(j))/(n-i-j+2)
extra=2*(b+1)*(j-i)**2/(a*(n-i-j+1)*(n-i))
check("weighted slack",sl-extra,[{b:j+v+z,a:j+v},{j:i+1+u}],(i,u,v,z))

def P(k,m,t):return (2*t+k-1)*k*(k+2*m-1)*(k+2*m)-(2*t+2*k-1)*(t+k-1)*m*(k+1)
def C(k,m):return k*(k+2*m-1)/m/(k+1)
def B(k,m):return 4*(t+k-Q(1,2))*(t+k-1)/(2*t+k-1)/(k+2*m)
def E(k):return (t+k)/(t+k-2)
def R(k,m):return (k+1)**2/(k*(k+2))*(k+2*m)/(k+2*m-1)*(1-Q(2,5)/t)
assert s.cancel(1+C(k-1,m)*(1-1/C(k+1,m-1))-C(k,m))==0
check("small t, k≥3",P(k,m,3*(k+m)-5),[{k:u+3,m:v+1}],(u,v))
check("small t, k=2",P(s.Integer(2),m,5),[{m:v+1}],(v,))
check("k=2 and t≥5",C(s.Integer(2),m)*B(1,m+1)-B(2,m),[{t:5+z,m:1+v}],(v,z))
H=C(k+1,m-1)+X
K=R(k-1,m)*E(k+1)/E(k)/R(k,m)
check("large induction",K*(H-R(k,m))*(H-1/R(k+1,m-1))-(H-1)**2,
      [{t:3*(k+m)-5+z},{k:2+u,m:2+v}],(u,v,z,X))
check("large slope",C(k+1,m-1)/(k+m)-(B(k+1,m-1)-B(k,m)*R(k,m)),
      [{t:3*(k+m)-5+z},{k:1+u,m:2+v}],(u,v,z))
print('Finished in',round(perf_counter()-tm,1),'seconds')
