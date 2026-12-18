"""Independent loss-sum verification of angle.log using exact integers."""
from pathlib import Path
from math import isqrt
from fractions import Fraction
import sys

if not __debug__:raise SystemExit('enable assertions')
N,D,T=256,2**32,10**6


def nodes():
    # Build lower and upper enclosures from the half-circle downwards.
    lo={0:D,N//2:0,N:-D}
    hi=lo.copy()
    step=N//4
    while step:
        for i in range(step,N//2,2*step):
            a,b=(D+lo[2*i])*D,(D+hi[2*i])*D
            l=isqrt(a//2)
            h=1+isqrt(b//2)
            assert 2*l*l<=a<=b<2*h*h
            lo[i],hi[i],lo[N-i],hi[N-i]=l,h,-h,-l
        step//=2
    assert all(lo[i]>hi[i+1]for i in range(N))
    return [lo[i] for i in range(1,N)]


def losses():
    L=[]
    for v in range(18001):
        u=isqrt((1000*v)**2//(73*72))
        assert u<T
        p=(T+72*u)*(T-u)**72
        y=1+isqrt((p-1)//T**71)
        L.append(T-y)
    return L


def verify(file):
    rows=[line.split()for line in file.read_text(encoding='ascii').splitlines()if line.strip()]
    assert len(rows)==37
    low=nodes()
    L=losses()
    step=D//N
    # Positive distances only. The opposite endpoint uses cos(pi-x)=-cos(x).
    penalties=[[(x-r*step)**2 for x in low if x>r*step] for r in range(1-N,N+1)]
    for j,row in enumerate(rows):
        n=4*j*(73-j)*10**6
        m=73*D**2
        loss=[sum(L[isqrt(n*w//m)]for w in seq)for seq in penalties]
        totals=[N*T-loss[N-1-r]-loss[N+r]for r in range(N)]
        value=max(totals)
        assert tuple(map(int,row[:3]))==(j,value,totals.index(value)),row
        # The printed decimal is informational. The certified value is value/(N*T).
        assert abs(Fraction(row[3])-Fraction(value,N*T))<=Fraction(1,10**16)
    print('All 37 maxima and first maximizing indices verified.')


if __name__=='__main__':
    verify(Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'angle.log')
