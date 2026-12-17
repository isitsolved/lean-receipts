"""Uniform coefficient majorants, computed using only exact integers."""
from fractions import Fraction as Q
from math import isqrt, factorial
from pathlib import Path
import sys
from functools import cache
import json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from RawPair import combine

if not __debug__:raise SystemExit('enable assertions')


def sqrt_floor(q):
    return isqrt(q.numerator//q.denominator)


@cache
def attenuation(j):
    # Quantile lower bound on |cos(theta)-b| with uniform theta.
    # Use the Taylor lower bound on exp(t) through degree 18.
    N=64
    step=1000
    total=0
    for i in range(N):
        q=Q(i,N)
        z=2*q*q if 2*i<=N else q
        a=sqrt_floor(Q(2*j*(73-j),73)*(z*step)**2)
        exp_floor=sum(a**h*step**(18-h)*(factorial(18)//factorial(h)) for h in range(19))
        square=Q((step+a)*step**17*factorial(18),exp_floor)
        r=sqrt_floor(square*step**2)
        total+=r+(r*r<square*step**2)
    return Q(total,step*N)


@cache
def powers(side):
    rows=json.loads((Path(__file__).resolve().parents[1]/'pairs.json').read_bytes())['at2']
    name=('point','line')[side]
    return tuple(map(min,zip(*(combine(z[name])for z in rows if z['a']))))


@cache
def costs(side,B=1315):
    out=[(1,0,0),(0,1,0)]
    for j in range(2,74):
        C=Q(((1+side)*B)**j*73**(73-j),j**j*(73-j)**(73-j))
        H=sqrt_floor(C*attenuation(j)**2)
        v=powers(side)[j]
        k=1
        while 2**v*3**k<=2*H:k+=1
        out.append((H,v,k))
    return tuple(out)
