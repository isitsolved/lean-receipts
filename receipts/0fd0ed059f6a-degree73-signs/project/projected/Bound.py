"""Count possible translated polynomials using dyadic derivatives and tame orbit multisets."""
from pathlib import Path
from math import gcd,comb,prod,isqrt
from fractions import Fraction as Q
import sys,json
from functools import cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'enhanced'))
from Envelope import attenuation
if not __debug__:raise SystemExit('enable assertions')
p=157
def orbit(d):return sum(p**gcd(i,d)for i in range(d))//d
def choices(d,m):return comb(orbit(d)+m-1,m)
# Nine fixed inertia points and 32 two-point inertia orbits.
axis=choices(1,2)*choices(7,1)
a0=axis*choices(1,4)*choices(7,4)
a1=axis*choices(2,2)*choices(14,2)
assert a0%p==a1%p==0
tame=(a0+a1)//p
def trits(n):
    k=0
    while 3**k<n:k+=1
    return k
def ceil_root(q):
    r=isqrt(q.numerator//q.denominator)
    return r+int(r*r<q)
@cache
def height(a,c=9541):
    # Bound to a thousandth; constants have squared length 73.
    D=2**a*p**32
    l,r=0,2000000
    while l+1<r:
        m=(l+r)//2
        if 73*m**72>=c**72*D:r=m
        else:l=m
    assert 73*l**72<c**72*D<=73*r**72
    return Q(r,1000)
@cache
def width(B,j):
    C=B**j*73**(73-j)/(j**j*(73-j)**(73-j))*attenuation(j)**2
    if j==2:C=min(C,B**2/4)
    return 4*C
def ideals(row,h):
    v=[(d//f+j)//e for e,f,d in row for _ in range(f)for j in range(e)]
    assert len(v)==73 and all(d%f==0 for e,f,d in row)
    return sum(min(h,s)for s in v)
def count(a,row,h,extra=0,c=9541):
    B=height(a,c)
    M=p*2**(2*h)
    loss=ideals(row,h)+extra
    assert loss<=72*h
    w=[ceil_root(width(B,j)/M**2)for j in range(2,74)]
    return 37*tame*2**(144*h-loss)*prod(w)
def best(a,row,c=9541):
    return min((count(a,row,h,c=c),h)for h in range(0,6))
def calculate(c=9541):
    data=json.loads((Path(__file__).resolve().parents[1]/'pairs.json').read_bytes())['at2']
    N=0
    assert len({x['a']for x in data if x['a']})==11
    for a0 in (152,190,222,226):
        rows=[x['point'] for x in data if x['a']==a0]
        if a0==152:
            # Merge all cases <=156 into one unrestricted dyadic stratum.
            n,h=count(156,rows[0],0,c=c),0
            a,m=156,1
        else:
            assert len(rows)==2
            a,m=a0,{190:16,222:32,226:96}[a0]
            assert all(ideals(v,4)==a for v in rows)
            n,h=max(best(a,row,c)for row in rows)
        N+=n*m
        print(a,height(a,c),m,h,trits(n),trits(m*n))
    print('tame overhead',trits(tame),'bound',trits(N),'max ratio',float(Q(N,3**trits(N))))
    return N
if __name__=='__main__':calculate()
