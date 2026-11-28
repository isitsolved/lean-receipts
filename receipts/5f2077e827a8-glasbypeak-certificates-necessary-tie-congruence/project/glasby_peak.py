"""Certify Byun--Poznanovic Conjecture 1.1(c) for all powers and weights
over a finite range of row lengths. No third-party dependencies."""
import argparse
from collections import Counter
from math import comb


def entries(m,a):
    powers=[a**i for i in range(m+1)]
    nums=[comb(m,i)*p for i,p in enumerate(powers)]
    dens=[[comb(r,i)*powers[i] for i in range(r+1)] for r in range(m+1)]
    return nums,dens


def peak(nums,dens,l,lo,hi):
    run=0
    best=[]
    x,y=0,1
    for r in range(hi+1):
        run+=nums[r]**l
        if r<lo:
            continue
        den=sum(d**l for d in dens[r])
        cmp=run*y-x*den
        if cmp>0:
            best=[r]
            x,y=run,den
        elif cmp==0:
            best.append(r)
    return best


def difference(nums,dens,r,s):
    """Numerator of R(r)-R(s) as a signed sum of integer powers."""
    mult=Counter(x*y for x in nums[:r+1] for y in dens[s])
    mult.subtract(x*y for x in nums[:s+1] for y in dens[r])
    return sorted(((x,c) for x,c in mult.items() if c),reverse=True)


def dominates(terms,l):
    partial=0
    for base,mult in terms:
        partial+=mult*base**l
        if partial<0:
            return False
    return partial>0


def certify(m,a):
    low=a*(m+1)//(2*a+1)
    high=m//2
    center=(a*m+a+2)//(2*a+1)
    nums,dens=entries(m,a)
    L=1
    tested=0
    diffs={}
    while L<=1024:
        for l in range(tested+1,L+1):
            winners=peak(nums,dens,l,low,high)
            if len(winners)!=1 or abs(winners[0]-center)>1:
                raise ValueError(('counterexample',m,a,l,winners,center))
        tested=L
        winner=winners[0]
        certified=True
        for r in range(low,high+1):
            if r==winner:
                continue
            key=winner,r
            if key not in diffs:
                diffs[key]=difference(nums,dens,winner,r)
            if not dominates(diffs[key],L):
                certified=False
                break
        if certified:
            return L
        L*=2
    raise RuntimeError(('certificate cutoff exceeded',m,a))


def checks():
    # Theorem 1.2(b), l=2 and a=1.
    for m in range(2,40):
        nums,dens=entries(m,1)
        assert peak(nums,dens,2,0,m)==[(m+2)//3]
    # Compare power-sum cross multiplication with literal fractions.
    from fractions import Fraction
    nums,dens=entries(13,3)
    for l in (1,3,7):
        z=[Fraction(sum(x**l for x in nums[:r+1]),sum(y**l for y in dens[r]))
           for r in range(14)]
        for r in range(1,14):
            signed=sum(c*b**l for b,c in difference(nums,dens,r,r-1))
            assert (signed>0)-(signed<0)==(z[r]>z[r-1])-(z[r]<z[r-1])


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--max-m',type=int,default=60)
    args=ap.parse_args()
    checks()
    counts=Counter()
    for m in range(2,args.max_m+1):
        h=m//2
        # Larger weights force the sole peak h by the two monotonicity bounds.
        threshold=h if m%2==0 else (h+1)//2
        for a in range(1,threshold):
            counts[certify(m,a)]+=1
    print(f'rows 2..{args.max_m}, all positive integer powers and weights')
    print('weight/row pairs requiring finite certificates:',sum(counts.values()))
    print('certificate starting powers:',sorted(counts.items()))

