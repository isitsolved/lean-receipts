"""Verify the stored degree-99 radial test. Standard library only, no floats."""
from pathlib import Path
from math import comb,factorial
import json

if not __debug__:raise SystemExit('enable assertions')


def linear(p,c):
    return [a-c*b for a,b in zip([0]+p,p+[0])]


def zeros(p,roots):
    for c in roots:p=linear(linear(p,c),c)
    return p


def translate(p,c):
    return [sum(comb(j,i)*p[j]*c**(j-i) for j in range(i,len(p))) for i in range(len(p))]


def interval(p,b):
    # Coefficients of (1+t)^n p(b/(1+t)), t>=0, cover [0,b] by continuity.
    n=len(p)-1
    return [sum(comb(n-i,j)*p[i]*b**i for i in range(n-j+1)) for j in range(n+1)]


def check():
    cert=json.loads(Path(__file__).with_name('Proof.json').read_bytes())
    u,z=[[int(c,16) for c in cert[k]]for k in ('u','z')]
    p=linear([-v for v in zeros(u,cert['X'])],240)
    q=zeros(z,cert['Y'])
    assert len(p)==len(q)==100 and min(p[0],q[0])>0
    for i,c in enumerate(q):
        assert c==(-1)**i*sum(p[j]*8**(j-i)*(factorial(j)//factorial(i))*comb(35+j,j-i)
                             for j in range(i,len(p)))
    assert min(translate(u,240))>=0
    b=1
    while min(translate(z,b))<0:
        b*=2
        assert b<=2048
    for count in (1,2,4,8,16,32,64):
        if b%count:continue
        d=b//count
        if all(min(interval(translate(z,i*d),d))>=0 for i in range(count)):
            break
    else:raise AssertionError('sign')
    print('dual sign verified through',b,'in',count,'subintervals and on the ray')
    assert (30*106*1000)**36*p[0]<(333*9493)**36*q[0]
    for s,B in [(272,1308),(232,890)]:
        assert 9493**72*73*2**s*157**32<(1000*B)**72
    for s,B in [(226,746),(232,790)]:
        assert 9493**72*2**s*157**32<73*(1000*B)**72
    print('gamma_72 < 9493/1000; squared length < 1308 (half pair), 890 (raw pair)')


if __name__=='__main__':check()
