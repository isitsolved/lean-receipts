"""Integer enclosures for the angular integral. No transcendental library."""
from math import isqrt
from fractions import Fraction
from functools import cache
if not __debug__:raise SystemExit('enable assertions')
N=256
D=2**32
T=10**6
@cache
def cosine(i):
    # interval for D*cos(pi*i/N)
    if i==0:return D,D
    if i==N//2:return 0,0
    if i>N//2:
        a,b=cosine(N-i)
        return -b,-a
    a,b=cosine(2*i)
    return isqrt(D*(D+a)//2),isqrt(D*(D+b)//2)+1
@cache
def distances():
    mesh=[cosine(i)for i in range(N+1)]
    assert all(-D<=a<=b<=D for a,b in mesh)
    assert all(mesh[i+1][1]<mesh[i][0] for i in range(N))
    return tuple(tuple(max(0,mesh[i+1][0]-(r+1)*D//N,r*D//N-mesh[i][1])for i in range(N))for r in range(N))
@cache
def envelope(v):
    # v/1000 <= s. u <= s/sqrt(73*72).
    u=isqrt((v*T//1000)**2//(73*72))
    assert 0<=u<T
    num=(T+72*u)*(T-u)**72
    den=T**73
    r=isqrt((T*T*num)//den)
    return r+int(r*r*den<T*T*num)
@cache
def grid(j):
    assert 0<=j<=36
    num=4*j*(73-j)*10**6
    den=73*D**2
    return tuple(sum(envelope(isqrt(num*d*d//den)) for d in row)for row in distances())
def integral(j):
    return Fraction(max(grid(min(j,73-j))),N*T)
if __name__=='__main__':
    for j in range(37):print(j,max(grid(j)),grid(j).index(max(grid(j))),float(integral(j)))
