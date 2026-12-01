"""Recompute the finite range and check exact witness products and omitted-prime budgets."""
from pathlib import Path
from array import array
from math import factorial,isqrt,prod
from itertools import accumulate
import json
from shortage_weighted import weights,small

def isprime(x):
    return x>=2 and all(x%k for k in range(2,isqrt(x)+1))

def small_valuations(x):
    ans=[]
    for p in small:
        k=0
        while x%p==0:x//=p;k+=1
        ans.append(k)
    return ans

def val_factorial(m,p):
    return sum(m//p**e for e in range(1,m.bit_length()+1) if p**e<=m)

def verify_relative(n,c,weight):
    m=2*n+c
    capacity=sum(w*(val_factorial(m,p)-2*val_factorial(n,p)) for w,p in zip(weight,small))
    required=0
    for p in range(max(isqrt(m),23)+1,m+1):
        if not isprime(p): continue
        omitted=(m//p-n//p)-n//p
        if not omitted: continue
        costs=[sum(w*e for w,e in zip(weight,small_valuations(a//p))) for a in range((n//p+1)*p,m+1,p)]
        required+=sum(sorted(costs)[:omitted])
    return required>capacity

def verify_all(root):
    data=[json.loads(l) for l in (root/'frontier-0-16.jsonl').read_text().splitlines()]
    assert [r['c'] for r in data]==list(range(17))
    ceiling=1<<20
    # Eratosthenes on odd numbers, separate from the C++ integer sieve.
    sieve=bytearray([1])*(ceiling+1);sieve[0:2]=b'\0\0'
    for k in range(2,isqrt(ceiling)+1):
        if sieve[k]:sieve[k*k::k]=b'\0'*((ceiling-k*k)//k+1)
    pi=array('I',accumulate(sieve))
    N=2*ceiling+17
    digits3=array('B',[0])*N
    for i in range(1,N):digits3[i]=digits3[i//3]+i%3
    weighted={(int(c),int(n)):int(j) for c,n,j in (l.split() for l in (root/'weighted-rejections.tsv').read_text().splitlines())}
    results={}
    for row in data:
        c=row['c'];last=row['last'];w=row['w']
        assert len(w)==len(set(w)) and all(last<x<=2*last+c for x in w) and prod(w)==factorial(last)
        failed=set(row['above']);audit=[0,0,0]
        for n in range(last+1,ceiling):
            m=2*n+c
            required=pi[m//3]-pi[m//4]
            capacity=c+2*n.bit_count()-m.bit_count()+(c+2*digits3[n]-digits3[m])//2
            if required>capacity:audit[0]+=1;continue
            if (c,n) in weighted:
                assert verify_relative(n,c,weights[weighted[c,n]]),(n,c)
                audit[1]+=1;continue
            assert n in failed,(c,n)
            audit[2]+=1;failed.remove(n)
        assert not failed
        results[c]=audit
        print(c,last,*audit,flush=True)
    (root/'finite-coverage.json').write_text(json.dumps(results))
if __name__=='__main__':verify_all(Path(__file__).parent)
