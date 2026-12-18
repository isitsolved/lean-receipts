"""Control collisions by double counting divisors in short intervals."""
from Sieve import *
import Sieve as S
@cache
def options(p,d,m,l):
    N=family(p,d,1)
    if l>N:return ()
    # For each of the l chosen descriptors, select its single polynomial.
    # A separate possibility is to reveal this group in full, with multiplicities.
    ans=[(i*d,comb(N,i),comb(l,i))for i in range(l+1)]
    ans.append((m*d,comb(N,l)*comb(m-1,l-1),1))
    return ans
@cache
def profile(p,shape):
    out=[0]*74
    for lengths in itertools.product(*(range(1,m+1)for d,m in shape)):
        # count by the maximum degree left to encode after the marked part
        bound=[p**j for j in range(74)]
        for choice in itertools.product(*(options(p,d,m,l) for (d,m),l in zip(shape,lengths))):
            degree=sum(d for d,_,_ in choice)
            numerator=prod(a for _,a,_ in choice)
            denominator=prod(a for _,_,a in choice)
            # d>73-k is also usable: once a marked part has been peeled,
            # the quotient is uniquely determined when its remaining degree <= k.
            for j in range(74):
                bound[j]=min(bound[j],numerator*p**max(j-degree,0)//denominator)
        for k in range(74):out[k]+=bound[73-k]
    return out
@cache
def improved(p,k):
    return min(tails(p,k),sum(profile(p,s)[k]for s in types[p]))
S.tails=improved
if __name__=='__main__':
    c=9493
    total=37*tame*prod(slots(height(156,c),p)[2:])
    for a,h,m in ((226,4,96),(222,4,32),(190,3,16)):
        n,s=plan(a,c,h)
        total+=m*n
    print('Total',trits(total),float(Q(total,3**trits(total))))
