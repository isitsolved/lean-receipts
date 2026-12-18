"""Low cyclic-rank tests for the adaptive choice, including each simple sector."""
from Trees import bill

def conv(a,b):
    return [sum(x*b[(j-i)%73]for i,x in enumerate(a))%3 for j in range(73)]

def sectors():
    # Project in the Frobenius-fixed part of F3[C73].  Since every element b
    # here has b^3=b, use 1-(b-lambda)^2 as its three spectral projectors.
    zero=[0]*73
    one=[1]+[0]*72
    seen={0}
    out=[[(x-1)%3 for x in one]]
    for j in range(1,73):
        if j in seen:continue
        orbit={j*pow(3,k,73)%73 for k in range(12)}
        assert len(orbit)==12
        seen.update(orbit)
        next_out=[]
        for lam in range(3):
            a=[int(i in orbit) for i in range(73)]
            a[0]=(-lam)%3
            p=[(x-y)%3 for x,y in zip(one,conv(a,a))]
            for e in out:
                z=conv(p,e)
                if z!=zero:next_out.append(z)
        out=next_out
    assert len(out)==6
    for i,e in enumerate(out):
        assert sum(e)%3==0
        for j,r in enumerate(out):
            assert conv(e,r)==(zero if i!=j else e)
    return out


if __name__=='__main__':
    for i,e in enumerate(sectors()):
        print(i, [bill(e,d)[:2]for d in (0,8,9)],flush=True)
