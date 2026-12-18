"""Independent first-layer savings in the dyadic derivative count."""
from Audit import *
from collections import Counter

def saving(row,h):
    # The only simple residue labels are X, X+1, X²+X+1.
    states=Counter({(0,0,0):1})
    n=0
    for e,f,d in row:
        assert d%f==0 and f in (1,2)
        c=min(e,h*e-d//f)
        assert c>=0
        if not c:continue
        n+=c*f
        q=2**f
        labels=[1,1] if f==1 else [1,1,2]
        new=Counter()
        for state,count in states.items():
            for a in range(1,c+1):
                # exact truncated valuation of the corresponding prime polynomial
                wt=(q-1)*q**(c-a-1) if a<c else 1
                power=(c+a-1)//a
                for l,mult in enumerate(labels):
                    u=list(state)
                    u[l]=max(u[l],power)
                    new[tuple(u)]+=wt*mult*count
        states=new
    assert sum(states.values())==2**n
    loss=Counter()
    for (x,y,z),wt in states.items():
        degree=x+y+2*z
        assert degree<=n
        loss[n-degree]+=wt
    return F(sum(2**(n-i)*v for i,v in loss.items()),2**(2*n)),min(loss)

def fixed():
    tame=0
    for mult in (((1,2),(7,1),(1,4),(7,4)),((1,2),(7,1),(2,2),(14,2))):
        tame+=prod(comb(pop(157,d)+m-1,m)for d,m in mult)//157
    totals=[0,0,0]
    for a,h,c in [(156,0,1),(190,3,16),(222,4,32),(226,4,96)]:
        M=157*2**(2*h)
        count=37*tame*2**(144*h-(a if h else 0))
        B=ceil_B(a)
        k0=1
        for q,k in sched.get(str(a),[]):
            for j in range(k0+1,k+1):count*=L(B,M,j)
            count*=tail(q,k)
            M*=q
            k0=k
        for j in range(k0+1,74):count*=L(B,M,j)
        if h:
            forms=sorted([r['point'] for r in rows if r['a']==a],key=lambda r:-len(r))
            frac=F(1,2) if a==226 else F(1,4)
            (u,i),(v,j)=[saving(row,h) for row in forms]
            avg=frac*u+(1-frac)*v
            print('row',a,'min loss',i,j,'factors',u,v,'weighted',avg,float(avg))
            for k,t in enumerate((max(u,v),avg,avg/2)):
                totals[k]+=int(c*count*t)
        else:
            for k in range(3):totals[k]+=count
    for name,N in zip(('worst','weighted','fixed cubic'),totals):
        print(name,trits(N),float(F(N,3**trits(N))))
if __name__=='__main__':fixed()
