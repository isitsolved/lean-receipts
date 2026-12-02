"""Independent prime-power enumeration using plain numerator-denominator bounds."""
from pathlib import Path
from math import isqrt,prod,gcd
from fractions import Fraction as F

def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def pair(p,a):
    # W = ((2a+1)p+2a-1)((2a+1)p-2a)/(p^(a+1)(p-1)).
    if a==0:return 1,1
    return ((2*a+1)*p+2*a-1)*((2*a+1)*p-2*a),p**(a+1)*(p-1)
def vals(p,a):return F((2*a+1)*p+2*a-1,p-1),F((2*a+1)*p-2*a,p**(a+1))
small=[2,3,5,7];big=[p for p in range(11,1100) if prime(p)]
maxima=[max(F(*pair(p,a)) for a in range(21)) for p in small];assert prod(maxima)<113
assert 113*F(3*(3*1099+4),1099*1100)<F(3,2)
assert 113*F((1+6*21)*(1+2*21),2**21)<F(3,2)
found=set()
def record(m,fac):
    if m==1:return
    L=V=F(1)
    for p,a in fac:
        l,v=vals(p,a);L*=l;V*=v
    if (L+1)*V<=2:return
    lo=max(1,int(1/V));hi=(m-1)//2;den=L.denominator;num=(L+1).numerator*den//(L+1).denominator
    if 4*lo*(m-lo)*den>m*num or lo>hi:return
    low,top=lo,hi
    while low<top:
        mid=(low+top+1)//2
        if 4*mid*(m-mid)*den<=m*num:low=mid
        else:top=mid-1
    found.add((m,lo,low))

def large(start,m,U,D,fac):
    record(m,fac)
    for idx in range(start,len(big)):
        p=big[idx];h,k=pair(p,1)
        if 2*U*h<=3*D*k:break # W(p) decreases for p>=11 by its explicit formula.
        for a in range(1,21):
            h,k=pair(p,a)
            if 2*U*h<=3*D*k:break
            large(idx+1,m*p**a,U*h,D*k,fac+[(p,a)])

def first(i,m,U,D,fac):
    if i==4:
        if 2*U>3*D:large(0,m,U,D,fac)
        return
    p=small[i]
    for a in range(21):
        u,d=pair(p,a)
        if 2*U*u*prod(maxima[i+1:])>3*D*d:first(i+1,m*p**a,U*u,D*d,fac+([(p,a)] if a else []))
first(0,1,1,1,[])
w=Path(__file__).parent
stored={tuple(map(int,l.split())) for l in (w/'strong-candidates.tsv').read_text().splitlines()}
assert found==stored,(len(found),len(stored),list(found^stored)[:3]);print('Independent numerator-denominator enumeration matched every one of',len(found),'modulus intervals.')
