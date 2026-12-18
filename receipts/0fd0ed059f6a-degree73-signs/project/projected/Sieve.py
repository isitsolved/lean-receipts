"""Bounds by interleaving prime constraints with exact coefficient intervals."""
from Bound import *
import itertools
if not __debug__:raise SystemExit('enable assertions')
types={int(q):[tuple((int(d),n)for d,n in r.items())for r in rows]for q,rows in json.loads(Path('types.json').read_bytes()).items()}
assert all(all(sum(d*m for d,m in w)==73 for w in rows) for rows in types.values())
@cache
def family(q,d,n):
    b=sum(q**gcd(d,i)for i in range(d))//d
    return comb(b+n-1,n)
@cache
def cost(q,shape,k):
    # Number of polynomial tails conditional on any prefix of length k.
    # Retain exactly n_d of each group of unordered orbit factors.
    best=q**(73-k)
    for ns in itertools.product(*(range(m+1)for d,m in shape)):
        free=73-k-sum(n*d for n,(d,_)in zip(ns,shape))
        if free<0:continue
        val=q**free*prod(family(q,d,n) for n,(d,_) in zip(ns,shape))
        best=min(best,val)
    return best
@cache
def tails(q,k):
    return min(q**(73-k),sum(cost(q,s,k)for s in types[q]))
@cache
def slots(B,M):
    return tuple([0,0]+[ceil_root(width(B,j)/M**2) for j in range(2,74)])
@cache
def stage(B,M,order):
    if not order:
        w=slots(B,M)
        a=[(1,())]
        for j in range(2,74):a.append((w[j]*a[-1][0],()))
        return a
    q=order[-1]
    prev=stage(B,M,order[:-1])
    w=slots(B,M*prod(order))
    a=[]
    for k in range(1,74):
        # Either add the last prime after fixing coefficient k or take a
        # coefficient with the previous prime set already enlarged.
        r=(prev[k-1][0]*tails(q,k),prev[k-1][1]+(k,))
        if k>1:r=min(r,(a[-1][0]*w[k],a[-1][1]))
        a.append(r)
    return a
def plan(a=226,c=9493,h=4,qs=None):
    if qs is None:qs=[151,179,79,103,211,229,47,107,139,11,13,43,59,71,109,137,163,199]
    B=height(a,c)
    M=p*2**(2*h)
    def score(order):
        return stage(B,M,order)[-1][0]
    order=()
    for q in qs:
        order=min([order]+[order[:i]+(q,)+order[i:]for i in range(len(order)+1)],key=score)
    for _ in range(3):
        for q in qs:
            t=tuple(u for u in order if u!=q)
            order=min([order,t]+[t[:i]+(q,)+t[i:]for i in range(len(t)+1)],key=score)
    s,K=stage(B,M,order)[-1]
    plan=tuple((q,k)for q,k in zip(order,K) if k<73)
    assert len(set(order))==len(order) and all(1<=k<=72 for q,k in plan)
    assert a in (190,222,226) and h>= (3 if a==190 else 4)
    num=37*tame*2**(144*h-a)*s
    print(a,trits(num),plan,flush=True)
    stage.cache_clear();slots.cache_clear()
    return num,plan
if __name__=='__main__':
    Qs=None if len(sys.argv)==1 else [11,13,43,47,59,71,79]
    c=9493
    total=37*tame*prod(slots(height(156,c),p)[2:])
    for a,h,m in ((226,4,96),(222,4,32),(190,3,16)):
        n,s=plan(a,c,h,Qs)
        total+=m*n
    print('Total',trits(total),float(Q(total,3**trits(total))))
