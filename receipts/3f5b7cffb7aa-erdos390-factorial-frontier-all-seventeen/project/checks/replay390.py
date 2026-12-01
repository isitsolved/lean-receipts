"""Generate and independently replay prime-pivot nonfactorization certificates."""
import argparse,json,math,gzip
from pathlib import Path
from functools import cache
from lower390 import lower_check

@cache
def prime(p):
    return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))

def verify(n,m,certificate):
    fac=math.factorial(n)
    allowed=[v for v in range(n+1,m+1) if fac%v==0]
    target,den=divmod(math.prod(allowed),fac)
    if den:
        assert not certificate
        return
    verifyset=set()
    assert len(certificate)==len({t for t,_ in certificate})
    by_prime={}
    for t,p in sorted(certificate):
        assert t>1 and target%t==0 and prime(p) and t%p==0
        if p not in by_prime:by_prime[p]=[v for v in allowed if v%p==0 and target%v==0]
        multiples=[v for v in by_prime[p] if t%v==0]
        free=t
        while free%p==0:free//=p
        power=t//free
        if math.prod(multiples)%power==0:
            # Distinct eligible factors carrying p. Every omitted subset would
            # have to use one of these complete selections at this pivot.
            products={1}
            for v in multiples:
                products.update([d*v for d in products if t%(d*v)==0])
            assert all(t//d in verifyset for d in products if d%power==0),(n,m,p,t)
        verifyset.add(t)
    assert target in verifyset,(n,m)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--generate',action='store_true');args=a.parse_args()
    base=Path(__file__).parent
    records=[json.loads(l) for l in (base/'frontier-0-16.jsonl').read_text().splitlines()];caps={}
    for row in records:
        for n in row['above']:caps[n]=max(caps.get(n,0),row['c'])
    bundle=base/'pivot-certificates.json.gz'
    if args.generate:
        results=[]
        for n,c in sorted(caps.items()):
            no,pivots,ct=lower_check(n,2*n+c,write=True);assert no
            results.append([n,c,sorted(pivots.items())])
        with gzip.open(bundle,'wt') as f:json.dump(results,f,separators=(',',':'))
    with gzip.open(bundle,'rt') as f:certificates=json.load(f)
    assert [(n,c) for n,c,_ in certificates]==sorted(caps.items())
    for n,c,cert in certificates:
        verify(n,2*n+c,cert)
        print(n,c,len(cert),flush=True)
    print('All exceptional upper exclusions replayed by exact subset products.',flush=True)
