from fractions import Fraction as F
from itertools import product
from math import floor,ceil
from pathlib import Path
import json
raw=[[1679,2198,1103,2724],[1262,1756,-824,681],[2091,2369,98,1230],[1363,1755,-472,711]]
box=[[F(v,1000) for v in row] for row in raw]
def closure(r,precision):
 w0,w1,x0,x1=box[r]
 e=box[(2*r)%4]; f=box[(2*r+1)%4]
 p0,p1=box[(r+1)%4][:2]
 m0,m1,y0,y1=box[(2*r-1)%4]
 assert 1<w0<w1 and m0>1 and 2*(w1-1)*max(abs(y0),abs(y1))<2*m0 and max(y0*y0,y1*y1)<2
 def k(w,m,y):return w*(2-w)/(m*(2+y*y))
 ml=[(2+k(w,m,y),w-k(w,m,y)*y) for w,m,y in product([w0,w1],[m0,m1],[y0,y1,F(0)])]
 v=[F(fn(op(z)*precision),precision) for z in zip(*ml) for fn,op in [(floor,min),(ceil,max)]]
 M0,M1,L0,L1=v
 assert e[0]<=M0<=M1<=e[1]
 assert 0<x0+L0 and e[2]*M1<=x0+L0 and x1+L1<=e[3]*M0
 def polys(x,M,L):
  R=x+L; T=R*R+2*M*M; N=2+x*x; D=2*T-M*N
  return [D-f[0]*T,f[1]*T-D,(2-p1-x)*T+N*R-f[2]*D,f[3]*D-(2-p0-x)*T-N*R]
 cert=[]
 for i in range(4):
  xp=[x0,(x0+x1)/2,x1] if i==1 else [x0,x1]
  for xl,xh in zip(xp,xp[1:]):
   grid=[(l,(h+l)/2,h) for l,h in [(xl,xh),(M0,M1),(L0,L1)]]
   coeff={key:polys(*(grid[j][key[j]] for j in range(3)))[i] for key in product(range(3),repeat=3)}
   for j in range(3):
    for key in list(coeff):
     if key[j]!=1:continue
     def val(s):return coeff[key[:j]+(s,)+key[j+1:]]
     coeff[key]=4*val(1)-val(0)-val(2)
   assert min(coeff.values())>=0,(r,i,float(min(coeff.values())))
   cert.append(dict(index=i,x=[xl,xh],minimum=min(coeff.values()),C=list(coeff.values())))
 return dict(r=r,ML=v,cert=cert)
def base():
 d=F(2)
 J=d*d+6*d+25
 S=3*d**4+9*d**3+18*d*d+157*d+197
 w2=2*(J+8)/J
 x2=(5*d**3+17*d*d+31*d-245)/(8*(J+8))
 w3=16*S/(25*d**4+84*d**3+238*d*d+1604*d+2401)
 x3=(5*d**7+44*d**6+254*d**5+799*d**4+2569*d**3+5826*d*d-8764*d-30429)/(4*J*S)
 k=w2*(2-w2)/(w3*(d+x3*x3));M=2+k;R=x2+d+w2-2-k*x3
 T=R*R+d*M*M; N=d+x2*x2;D=2*T-M*N
 vals=[(w2,x2),(w3,x3),(M,R/M),(D/T,((d-w3-x2)*T+N*R)/D)]
 for i,(w,x) in enumerate(vals):
  a,b,l,h=box[(i+2)%4]
  assert w>0 and (not i or a<=w<=b and l<=x<=h)
 return vals

if __name__=='__main__':
 assert __debug__
 expected=['0.0044618720128','0.00342675','0.02731441296','0.3238540714864']
 for j,row in enumerate([closure(i,10000) for i in range(4)]):
  print(j,[str(v) for v in row['ML']],min(v['minimum'] for v in row['cert']))
  assert min(v['minimum'] for v in row['cert'])==F(expected[j])
 print("Starting pairs",base())
