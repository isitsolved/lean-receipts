"""Exact square relating the two functions. Keep next to Control.py."""
import Control as c
from Control import (add,scale,sub,zero,one,mul,sigma,basis,xx,uu,form,Ring)
from itertools import product
if not __debug__: raise RuntimeError("Run without -O")

a=zero
for n,v in zip((14,6,-8,-2),basis):
    a=add(a,scale(n,v))

for T in range(91):
    p=mul(uu,sub(scale(T,one),xx))
    f=[one]+[sigma(p,pow(j,-1,7)) for j in range(1,7)]
    def factors(indices):
        r=one
        for j in indices:r=mul(r,f[j])
        return r
    D=factors(range(1,7))
    R=1+4*T+9*T**2+8*T**3+4*T**4+2*T**5+T**6
    assert D==scale(7*R,one)
    c.carry={(i,j):factors(k for k in range(1,7) if (i*k)%7+(j*k)%7>=7)
             for i,j in product(range(7),repeat=2)}
    g=Ring([scale(17,D)]+[
        mul(sub(scale(T,sigma(a,i)),sigma(a,2*i)),
            factors(j for j in range(1,7) if (i*j)%7<3)) for i in range(1,7)])
    x,y,z,w=[form(b,T) for b in basis]
    Y=x+y-z
    X=Y+y-w
    S=z-X-Y
    L=7*y
    S2=S*S
    SY=S*Y
    Y2=Y*Y
    B=S2+7*SY+14*Y2
    B2=B*B
    N=(3*S2+49*SY+147*Y2)*L+49*S*(S+3*Y)*Y
    Z=(S*Y*(686*Y2*Y2+2058*SY*Y2+1323*S2*Y2+322*S2*SY+28*S2*S2)
       +L*Y*(-3430*Y2*Y2-2254*SY*Y2-434*S2*Y2-7*S2*SY+4*S2*S2)
       +L*L*Y2*(-98*Y2-42*SY-5*S2))
    assert (g*B2*B2*N*Y-(7*R)*Z*Z).vanishes()
print("square identity verified at 91 inputs, all seven components")
