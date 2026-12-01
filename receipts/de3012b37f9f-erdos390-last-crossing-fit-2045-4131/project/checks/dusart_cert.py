"""Exact rational certificate for the 13 moving prime intervals for all L >= 15."""
from fractions import Fraction as F
from math import floor,ceil,prod
from pathlib import Path
import json

def small_log(x):
    assert 1<=x<=2
    z=(x-1)/(x+1);N=13
    lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(N))
    return lo,lo+2*z**(2*N+1)/((2*N+1)*(1-z*z))
def log_bounds(q):
    j=0
    while q>2:q/=2;j+=1
    lo,hi=small_log(q);a,b=small_log(F(2))
    return lo+j*a,hi+j*b
def mul_linear(p,c):
    return [c*p[0]]+[p[i-1]+c*p[i] for i in range(1,len(p))]+[p[-1]]
def all_but(constants,skip=None):
    res=[F(1)]
    for i,c in enumerate(constants):
        if i!=skip:res=mul_linear(res,c)
    return res

def certificate():
    unit=10**6;components=[]
    for r in range(1,14):
        a,b=F(2,2*r+1),F(1,r+1)
        l,_=log_bounds(1/a);_,u=log_bounds(1/b)
        A=1+F(floor(unit*l),unit);B=F(11,10)+F(ceil(unit*u),unit)
        components += [(a,A),(-b,B)]
    offsets=[F(15)-h for _,h in components]
    assert all(c>0 for c in offsets)
    coeff=[-x/40 for x in all_but(offsets)]
    # Multiply L*(D(L)-D0)-1/40 by all positive denominators, with L=15+t.
    for i,(w,h) in enumerate(components):
        p=mul_linear(all_but(offsets,i),F(15))
        for j,v in enumerate(p):coeff[j]+=w*h*v
    assert all(c>0 for c in coeff),[(i,float(c)) for i,c in enumerate(coeff) if c<=0]
    return components,coeff
if __name__=='__main__':
    comp,coeff=certificate()
    print('All',len(coeff),'coefficients positive. Constant',float(coeff[0]),'leading',float(coeff[-1]))
    rows={'intervals':[[str(a),str(b)] for a,b in comp],'coefficients':[str(c) for c in coeff]}
    Path('dusart-certificate.json').write_text(json.dumps(rows,indent=2))
