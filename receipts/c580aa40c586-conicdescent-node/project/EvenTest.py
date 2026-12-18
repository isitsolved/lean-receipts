from fractions import Fraction as Q
def red(x,m):return x.numerator*pow(x.denominator,-1,m)%m
def pair(u,v):
 R=25*u**6+32*u**5*v-8*u**4*v**2-46*u**3*v**3-4*u**2*v**4+4*u*v**5-11*v**6
 S=-3*u**7-7*u**6*v+8*u**4*v**3+6*u**3*v**4-u**2*v**5-3*u*v**6-v**7
 c=[1,-236,1666,-3360,3395,-1736,42,228,1]
 W=sum(c[i]*u**i*v**(8-i) for i in range(9))
 R=Q(R,(u+v)**2)
 F=Q((4*u*u-3*v*v)*(u-v)**2*S*S,4*(u+v)**6)
 der=(R*R-W)/48
 assert red(der,3)!=0 and red(F,9)==0
 if red(F/9,3)==0:return None
 z=der**2/(4*(F/9))-3*R/2
 return red(z,27),red(W,27)
def test(u,v):
 val=pair(u,v)
 if val==None:return None
 x,W=val
 assert x%3==1
 a=next(j for j in range(1,27,3)if (j*j-W)%27==0)
 # Coefficients scaled by 9: 81 A=-27W/16, 729 B divisible by 27.
 # On y^2=x^3 the smooth multiplication formula is x -> x/n^2.
 return tuple((4*x*pow(j*j*a,-1,27)+5)%27 for j in [4,5])
if __name__=='__main__':
 for e in [1,4]:
  for cusp in [1,0]:
   vals=set()
   for z in (range(27) if e==1 else [0]):
    u,v=(1+3**e*z,1) if cusp else (1,3**e*z)
    if e==1 and z%9 not in (4,5):continue
    a=test(u,v)
    if a is not None:
     assert all(k%(9 if e==1 else 27)for k in a)
    vals.add(a)
   print(e,cusp,vals)
 print("PASS values at three")
