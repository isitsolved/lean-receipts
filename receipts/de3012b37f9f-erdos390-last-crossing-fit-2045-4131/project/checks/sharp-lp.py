"""Find short exact separating scores or directly verifiable integral witnesses."""
import json,sys,time
from pathlib import Path
from math import factorial,prod
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import lil_matrix,eye,hstack,csc_matrix
def factors(x):
    answer={}
    p=2
    while p*p<=x:
        while x%p==0:
            answer[p]=answer.get(p,0)+1
            x//=p
        p+=1
    if x>1: answer[x]=1
    return answer



def examine(n,h,timelimit):
    f=factorial(n);M=2*n+h;allowed=[v for v in range(n+1,M+1) if f%v==0]
    t,r=divmod(prod(allowed),f)
    if r:return dict(denominator=True)
    va=[(v,factors(v)) for v in allowed if t%v==0]
    primes=sorted(set().union(*(s.keys() for _,s in va)))
    # Include every prime in t even if no eligible factor contains it.
    primes=set(primes)
    for v in allowed:primes.update(p for p in factors(v) if not t%p)
    primes=sorted(primes)
    bs=[]
    for p in primes:
        b=0;s=t
        while s%p==0:s//=p;b+=1
        bs.append(b)
    ps={p:i for i,p in enumerate(primes)};ncol=len(va)
    A=lil_matrix((len(primes),ncol))
    for j,(v,fac) in enumerate(va):
        for p,c in fac.items():A[ps[p],j]=c
    A=A.tocsc();B=np.array(bs)
    obj=np.concatenate((-B,np.ones(ncol)))
    relax=linprog(obj,A_ub=hstack([A.T,-eye(ncol)],format='csc'),b_ub=np.zeros(ncol),bounds=[(-1,1)]*len(primes)+[(0,None)]*ncol,method='highs')
    assert relax.success,relax.message
    if relax.fun<-1e-7:
        for scale in [1,2,3,4,6,12,60,10**5]:
            wts=[round(float(v)*scale) for v in relax.x[:len(primes)]]
            d={p:v for p,v in zip(primes,wts) if v}
            required=sum(v*b for v,b in zip(wts,bs))
            cap=sum(max(0,sum(d.get(p,0)*k for p,k in fac.items())) for _,fac in va)
            if required>cap:return dict(weights=d,gap=required-cap)
    result=milp(np.zeros(ncol),integrality=np.ones(ncol),bounds=Bounds(np.zeros(ncol),np.ones(ncol)),constraints=LinearConstraint(A,B,B),options={'time_limit':timelimit})
    if result.x is not None:
        omitted={v for (v,_),x in zip(va,result.x) if x>.5};w=sorted(set(allowed)-omitted)
        assert prod(w)==f
        return dict(w=w)
    return dict(mip_status=result.status)

if __name__=='__main__':
    dest=Path('sharp-lp-results.jsonl');done={json.loads(l)['n'] for l in dest.read_text().splitlines()} if dest.exists() else set()
    rows=[tuple(map(int,l.split())) for l in Path('sharp-weighted.tsv').read_text().splitlines()]
    for n,h in reversed(rows):
        if n in done:continue
        start=time.monotonic();result=examine(n,h,float(sys.argv[1]) if len(sys.argv)>1 else 3)
        print(n,h,list(result),round(time.monotonic()-start,2),flush=True)
        with dest.open('a') as f:print(json.dumps(dict(n=n,h=h,**result)),file=f)
        if 'w' in result:break
