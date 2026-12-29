"""Exact finite checks of Liu's original factorial-scaled coefficient rows.

No external packages. Execute with Python 3.10 or newer, without -O.
We expand both copies of K directly from factorials / rising products, then
obtain 1/K by a finite geometric polynomial product. No continued fraction,
antidiagonal recurrence, or inherited Bessel project code is used.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, prod
from pathlib import Path
import csv, sys

def factors(a):
    d=2
    while d*d<=a:
        while a%d==0:
            yield d
            a//=d
        d+=1
    if a>1:
        yield a

def denominator(p,q,M):
    # Choose D with j! * product(p+i*q, i=0..j-1) dividing D^j.
    if p+M*q>10**6:
        return factorial(M)*prod(p+i*q for i in range(M))
    all_factors=Counter()
    ceil_powers=Counter()
    for j in range(1,M+1):
        all_factors.update(factors(j))
        all_factors.update(factors(p+(j-1)*q))
        for r,h in all_factors.items():
            ceil_powers[r]=max(ceil_powers[r],(h+j-1)//j)
    return prod(r**v for r,v in ceil_powers.items())

def mul(a,b,M):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(M+1)]

def scaled_kernel(t,M):
    p,q=t.numerator,t.denominator
    D=denominator(p,q,M)
    coeff=[]
    for j in range(M+1):
        x,y=divmod((-q*D)**j,factorial(j)*prod(p+i*q for i in range(j)))
        assert not y
        coeff.append(x)
    # Phi_t(D*y)^(-1) = prod_{b=1,2,4,...} (1 + (1-Phi_t(D*y))^b)
    one=[1]+[0]*M
    inv=one[:]
    h=[u-v for u,v in zip(one,coeff)]
    b=1
    while b<=M:
        inv=mul(inv,[u+v for u,v in zip(one,h)],M)
        b*=2
        if b<=M:
            h=mul(h,h,M)
    assert mul(inv,coeff,M)==one
    return D,coeff,inv

def direct(t,N,D,h,inv):
    n=2*N
    # Direct coefficient of the quotient, multiplied by D^N.
    raw=[0]*(n+1)
    for u in range(N+1):
        for v in range(N-u+1):
            m=N-u-v
            weight=h[u]*h[v]*inv[m]
            for a in range(2*m+1):
                raw[2*u+a]+=comb(2*m,a)*weight
    assert raw==raw[::-1]
    fact=[factorial(i)*factorial(n-i) for i in range(n+1)]
    row=[x*y for x,y in zip(raw,fact)]
    if not N:
        assert row==[1]
        return (1,0,0,0,0,0,'','1')
    assert row[0]==row[-1]==0
    assert all(x>0 for x in row[1:-1])
    equalities=strict=0
    for i in range(1,n):
        a,b=min(i,n-i),max(i,n-i)
        gap=row[i]**2-row[i-1]*row[i+1]
        assert gap>0
        strict+=1
        # Quantitative contribution of the (0,1) pair to the gap.
        slack=gap*n*(n-1)-b*(b+1)*row[1]**2
        assert slack>=0 and ((slack==0)==(a==1))
        equalities+=int(slack==0)
    # Recover gamma coordinates independently by lower-triangular inversion.
    gamma=[]
    for k in range(N+1):
        g=raw[k]-sum(comb(n-2*j,k-j)*gamma[j] for j in range(k))
        gamma.append(g)
        assert g>=0 and ((g==0)==(k==0))
        # b_k * [y^(N-k)] Phi_(t+k)/Phi_t, computed from the direct polynomials.
        p,q=t.numerator,t.denominator
        num=(-2)**k*prod(2*p-q+2*j*q for j in range(k))
        den=prod(2*p-q+j*q for j in range(k))
        conv=sum(comb(j,k)*h[j]*inv[N-j] for j in range(k,N+1))
        assert num*conv==den*g
    V=[gamma[k]*fact[k] for k in range(N+1)]+[0]
    assert V[0]==0 and V[1]==row[1]
    checks=rises=0
    for i in range(N):
        for j in range(i+1,N+1):
            delta=V[i]*V[j+1]-V[i+1]*V[j]
            assert (n-i)*delta<=2*(j-i)*V[i]*V[j]
            checks+=1
            rises+=int(delta>0)
    # Compact samples for the report.
    small=N<=5 and max(t.numerator,t.denominator)<100
    return (n+1,strict,equalities,checks,rises,N+1,
            str(Q(row[1],D**N)) if small else '',str(Q(row[N],D**N)) if small else '')

def cases():
    for t in (Q(500001,1000000),Q(51,100),Q(3,4),Q(1),Q(2),Q(399,100),Q(4),Q(401,100),
              Q(499,100),Q(5),Q(501,100),Q(7),Q(51),Q(100),Q(10**40+123),Q(2**90+1,2**91)):
        yield t,list(range(13))
    for N in (3,4,5,8,16,24,32,52,53,54,64):
        for sign in (-1,0,1):
            yield Q(3*N-5)+Q(sign,3),[N]
    for t in (Q(3,4),Q(1),Q(2),Q(5),Q(51),Q(52),Q(200),Q(10**4)):
        yield t,[15,28,52,53,64]

def main():
    assert __debug__
    seen=set()
    totals=Counter()
    dest=Path(__file__).with_name("bessel-direct.csv")
    with dest.open("w",encoding="utf8",newline="") as fp:
        table=csv.writer(fp)
        cols=['entries','strict_gaps','quantitative_equalities','slope_tests','ratio_increases','product_tests','A1','AN']
        table.writerow(['t','N','cut']+cols)
        for t,orders in cases():
            data=scaled_kernel(t,max(orders))
            for N in orders:
                if (t,N) in seen:
                    continue
                seen.add((t,N))
                res=direct(t,N,*data)
                totals.update(dict(zip(cols[:6],res[:6])))
                phase='empty' if N<3 else ('below' if t<3*N-5 else ('at' if t==3*N-5 else 'above'))
                table.writerow([str(t),N,phase,*res])
                totals[phase]+=1
            fp.flush()
    print('Passed',len(seen),'distinct (t,N) cases over',len(set(t for t,N in seen)),'parameter values.')
    for k,v in totals.items():
        print(k,v)

if __name__=='__main__':
    if sys.flags.optimize:
        raise SystemExit("Run without optimization so that assertions are active.")
    main()
