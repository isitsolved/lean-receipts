"""Arithmetic of the marked cyclic cubic over Roberts' x-line."""
from fractions import Fraction as Q
import sys
if not __debug__:raise SystemExit("Enable assertions")
def times(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return v
def add(*args):
    v=[0]*max(map(len,args))
    for a in args:
        for i,x in enumerate(a):v[i]+=x
    while len(v)>1 and v[-1]==0:v.pop()
    return v
def sc(k,a):return [k*t for t in a]
def diff(a):return [i*x for i,x in enumerate(a)if i]
def ev(a,b):
    r=[0]
    for c in reversed(a):r=add(times(r,b),[c])
    return r
def red(a,b):
    assert b[-1]==1
    while len(a)>=len(b):a=add(a,[0]*(len(a)-len(b))+sc(-a[-1],b))
    return a
def powp(a,n):
    r=[1]
    for _ in range(n):r=times(r,a)
    return r
def at(a,t):return ev(a,[t])[0]
F=[2187,-2187,2430,-3366,-441,2401]
R=times([9,6,49],[3,1])
D=add(times([0,-1,1],add(sc(3,times(diff(F),R)),times(F,diff(R)))),times([9,-11],times(F,R)))
assert add(times(powp(F,3),R),sc(-1,powp(D,2)))==[0]*9+sc(2**30*3**9,[1,-2,1])
N=[3,-9,-3,1]
H=[-13,-9,13,1]
assert add(times(diff(N),H),sc(-1,times(N,diff(H))))==sc(16,powp([3,0,1],2))
assert red(add(sc(49,N),times(H,[3,-12])),[3,0,1])==[0]
assert red(ev(H,[3,2,-4]),[-1,-2,1,1])==[0]
assert red(ev(N,[1,-2]),[1,-3,0,1])==[0]
def transform(p):
    return add(*(sc(k,times(powp([-3,1],i),powp([1,1],3-i)))for i,k in enumerate(p)))
assert transform(N)==sc(-8,N) and transform(H)==sc(-8,H)
def family(s):
    s=Q(s)
    if not at(H,s):raise ValueError("cusp above infinity")
    x=at(N,s)/at(H,s)
    f,r,d=at(F,x),at(R,x),at(D,x)
    if not (x*(x-1)*f*r*d):raise ValueError("excluded value")
    j=f**3*r/(f**3*r-d*d)
    p,q=-3*f*r,-2*r*d
    assert 4*p**3/(4*p**3+27*q*q)==j
    return x,j,p,q
if __name__=="__main__":
    print("Belyi identity, cubic deck action, ramification and both cusp fields OK")
    s=Q(sys.argv[1])if len(sys.argv)>1 else Q(0)
    x,j,p,q=family(s)
    print("s =",s,"x =",x,"j =",j)
    print("cubic Z^3+p*Z+q has p =",p,"q =",q)
