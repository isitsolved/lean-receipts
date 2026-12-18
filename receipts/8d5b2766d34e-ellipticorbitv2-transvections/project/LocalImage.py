"""Pole loci and a simultaneous 2,7-adic intersection from the rational conic."""
from Inner import *
from pathlib import Path

from Elliptic import conic,branch,tables,obstruction
def residue(a,p):
    return int(a.numerator)*pow(int(a.denominator),-1,p)%p
def val(a,p):
    assert a
    n=0
    while a.numerator%p==0:a/=p;n+=1
    while a.denominator%p==0:a*=p;n-=1
    return n,residue(a,8 if p==2 else p)
assert add(N,sc(-1,H))==[16,0,-16]
assert all(at(H,n)%16==8 for n in range(1,16,2))
assert all(at(N,n)%7 for n in range(7))
assert [n for n in range(7)if not at(H,n)%7]==[5]
assert ev(H,[5,7])==sc(49,[8,28,28,7])
assert ev(F,[1,16])==sc(1024,[1,44,3424,75520,740096,2458624])
assert ev(R,[1,16])==sc(256,[1,30,300,784])
dy=ev(D,[1,16])
assert dy[:2]==sc(2**19,[-1,-81]) and all(x%2**20==0 for x in dy[2:])
for s in range(7**3):
    if s in (1,):continue
    x,j,*_=family(s)
    m,u=val(j,7)
    if s%7 in (0,3,4):
        assert residue(x,7)==3 and residue(j,7)==2
    elif s%7 in (1,6):
        assert m<0 and m%2==0 and u in (3,5,6)
    elif s%7==2:
        assert residue(x,7)==2 and m==3*val(Q(s*s+3),7)[0] and u in (2,5)
    else:
        assert val(x,7)==(-2,1) and val(at(F,x),7)[0]==-5
        assert m==3*val(Q(s*s+3),7)[0]+1 and u in (1,6)
assert {residue(family(7*n)[1],49) for n in range(7)}=={2+7*n for n in range(7)}
h=Q(-49,45)
t,a,b,d,r,s=conic(h)
assert t==Q(-2119,2205)
c,J=branch(a,b,r,s)
for p,k,leading in [(2,6,3),(7,1,6)]:
    assert val(J,p)==(-2*k,leading)
    assert val(d,p)[0]-3*val(-48*a,p)[0]==2
    print("p",p,"v and unit of J",val(J,p),"of 3(J-1)",val(3*(J-1),p))
    scale=p**(2*k)
    u=1
    def fun(u):return scale*(family(Q(1,p**k*u))[1]-J)
    for n in range(3 if p==2 else 1,30):
        u=next(u+p**(n-(p==2))*i for i in range(p)if residue(fun(u+p**(n-(p==2))*i),p**(n+1))==0)
    print("u",u,"v of scaled error",val(fun(u),p)[0])
assert obstruction(J,tables(5,True))==5
print("Obstruction at 5")
