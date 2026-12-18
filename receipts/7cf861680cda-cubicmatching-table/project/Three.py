"""Arithmetic checks for the local classification at 3. Python 3.11+."""
assert __debug__
from collections import Counter
class S:
 def __init__(self,a):
  self.c=a if type(a)==dict else {(0,0,0):a}
 def __add__(self,b):
  if not isinstance(b,S): b=S(b)
  c=Counter(self.c);c.update(b.c)
  return S({k:x for k,x in c.items()if x})
 __radd__=__add__
 def __mul__(self,b):
  if not isinstance(b,S): b=S(b)
  c=Counter()
  for a,x in self.c.items():
   for d,y in b.c.items():c[tuple(i+j for i,j in zip(a,d))]+=x*y
  return S({k:x for k,x in c.items()if x})
 __rmul__=__mul__
 def __pow__(self,n):
  return S(1) if n==0 else self*self**(n-1)
 def __sub__(self,b):return self+(-1*b)
 def __rsub__(self,b):return b+(-1*self)

def v(n):
 assert n
 r=0
 while n%3==0:n//=3;r+=1
 return r
def terms(A,B,r):
 f=r**3+A*r+B
 k=3*r*r+A
 q=12*r*f-k*k
 w=8*f*f
 P=3*q*q-36*k*w+4*k*k*q
 I=(32*k**3-108*w+36*q*k)**2+81*(4*k*k*q*q+4*q**3-108*w*w+72*q*k*w)
 return f,I,P
def check(poly,base,leaders):
 assert all(poly.c[i,j,0]==c for i,j,c in leaders)
 for (i,j,k),c in poly.c.items():
  assert k==0
  if (i,j,c) in leaders: continue
  assert any(i>=a and j>=b and v(c)-base+i-a+4*(j-b)>=(v(d)-base+1) for a,b,d in leaders),(i,j,c)
def run():
 x=S({(1,0,0):1});y=S({(0,1,0):1});z=S({(0,0,1):1})
 f,I,P=terms(y,z,x)
 for g,d,b in [(I,10,9),(P,8,6)]:
  assert max(i for i,j,k in g.c)==d
  assert all(v(c)+2*(d-i)>b if i<d else v(c)==b for (i,j,k),c in g.c.items())
 assert I.c[10,1,0]==-314928 and P.c[8,0,0]==-729
 f,I,P=terms(-3,2+y,1+x)
 check(I,6,[(6,0,47775744),(4,1,35831808),(2,2,8398080),(0,3,559872),(3,2,8211456)])
 check(P,3,[(5,0,-13824),(2,1,1728),(0,2,432)])
 f,I,P=terms(-27,54+y,-5+x)
 check(I,12,[(4,0,2229025112064),(1,1,82556485632),(0,2,728580096)])
 check(P,6,[(3,0,23887872),(0,1,-110592)])
 assert f.c[0,0,0]==64 and f.c[1,0,0]==48
 for g,lead in [(I,[(4,0),(1,1)]),(P,[(3,0),(0,1)])]:
  assert [g.c[a,b,0]//3**v(g.c[a,b,0])%9 for a,b in lead]==[7,7] if g is I else [g.c[a,b,0]//3**v(g.c[a,b,0])%9 for a,b in lead]==[8,8]
 f,I,P=terms(-27,54+y,x)
 for g,d,b in [(I,10,12),(P,8,6)]:
  assert max(i for i,j,k in g.c)==d
  assert all(v(c)+7*j>=b for (i,j,k),c in g.c.items())
  assert v(g.c[d,0,0])==b
 assert I.c[9,0,0]//3**12%3==2 and I.c[10,0,0]//3**12%3==1
 assert (7,0,0) not in P.c
 for n in [2,-11,-13]:
  for m in range(2 if n==2 else 1,8):
   h=3*m-n
   for lam in [1,2,4,5,7,8]:
    eps=3**h*lam
    for z in [1,2,4,5,7,8]:
     b=54+27*eps;r=-5+3**m*z
     f,i,p=terms(-27,b,r)
     delta=-16*(4*(-27)**3+27*b*b)
     den=729*1728*f*f*delta*p**3
     j=-i**3
     assert v(j)-v(den)==n
     assert ((j//3**v(j))*lam+(den//3**v(den))*z**3)%9==0
 for h in range(4,17):
  for lam in [1,2,4,5,7,8]:
   eps=3**h*lam
   delta=-432*eps*(4+eps)
   assert v(delta)-6==h-3
   assert (delta//3**v(delta)+lam)%9==0
   for m in range(1,9):
    for z in range(1,82):
     if not z%3:continue
     f,i,p=terms(-3,2+eps,1+3**m*z)
     if not f or v(f)%2!=1 or f//3**v(f)%3!=1 or not i*p:continue
     den=729*1728*f*f*delta*p**3
     j=-i**3
     n=v(j)-v(den)
     assert n not in [2,-11]
     if n==-13 and (j//3**v(j)-den//3**v(den))%3==0:
      assert (h==2*m+1 and lam%3==2) or (h==2*m+2 and m>=3)
 for a in range(9):
  s=3*a
  N=s**3-3*s**2-9*s+3;H=s**3+13*s**2-9*s-13
  f=2401*N**5-441*N**4*H-3366*N**3*H**2+2430*N**2*H**3-2187*N*H**4+2187*H**5
  r=(49*N*N+6*N*H+9*H*H)*(N+3*H)
  assert v(f)==v(r)==5
  assert (f//3**5)**3*(r//3**5)*pow(2**30*(N//3)**9*(N-H)**2*H**7,-1,9)%9==2
 print('Three-adic coefficient checks passed.')
if __name__=='__main__':run()
