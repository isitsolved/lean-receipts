"""Binary projective incidence transform on dyadic inertial invariants."""
from Pairs import pts,act,parts,mul,norm,product
from RealSearch import rows,patterns
from Candidate import mul as times, pattern
from pathlib import Path
from collections import Counter
import json
def dot(x,y):return mul(x[0],y[0])^mul(x[1],y[1])^mul(x[2],y[2])
lines=[[j for j,x in enumerate(pts)if not dot(x,y)]for y in pts]
assert all(len(L)==9 for L in lines)
def close(A):
    U={0}
    for a in A:U|={b^a for b in U}
    return sorted(U)
def check():
    n=nh=0
    for X in {tuple(close(i))for i in product(range(8),repeat=2)}:
        if len(X)>1:
            U=parts(range(73),[act((x,0,0,1),True)for x in X])
            labels={j:1<<i for i,B in enumerate(U)for j in B}
            for u in range(8):
                p=pts.index(norm(u,0,1))
                assert all(act((x,0,0,1),False)[p]==p for x in X)
                val=0
                for j in lines[p]:val^=labels[j]
                assert val==labels[pts.index((0,1,0))]
                nh+=1
        for r in (1,2):
            gens=[act((x,0,0,1),True)for x in X]+[act((0,0,z,1),True)for z in [1,2,4]]
            if r==2:gens+=[act((0,y,0,1),True)for y in [1,2,4]]
            # Use orbit IDs as independent bits. Sums are linear.
            A={}
            for i,B in enumerate(parts(range(73),gens)):
                for j in B:A[pts[j]]=1<<i
            def add(L):
                s=0
                for x in L:s^=x
                return s
            T=A[0,0,1]
            S=T^add(A[0,1,v]for v in range(8))
            C=add(A[1,b,0]for b in range(8))
            assert S==add(A.values())
            assert not C or len(X)==1
            if r==2:assert S==T
            for line,I in zip(pts,lines):
                u,v,h=line
                expect=(A[0,1,mul(v,next(x for x in range(1,8)if mul(h,x)==1))]^C if h else T if v else S)
                assert add(A[pts[j]]for j in I)==expect
                n+=1
    assert n==2190
    assert nh==112
    print('horizontal identities checked',nh)
    print('binary linear identities checked',n)
def powpoly(f,n):
    x=1
    for _ in range(n):x=times(f,x)
    return x
def possible():
    # c is the single degree-seven Frobenius orbit of fixed values,
    # encoded by its minimal polynomial or a seventh power.
    from RealSearch import div
    primes=[p for p in range(128,256)if all(div(p,q)[1]for q in range(2,16))]
    assert len(primes)==18
    D=primes+[powpoly(2,7),powpoly(3,7)]
    shift={}
    for c in D:
        a=0
        for i in range(8):
            if (c>>i)&1:a^=powpoly(3,i)
        assert a in D
        shift[c]=a
    out=[]
    for i,row in enumerate(rows):
        if not row['r']:continue
        costs={}
        for T,B,c,C in product(range(2),range(2),D,range(1 if row['m'] else 2)):
            if row['r']==2 and c!=powpoly(2+B,7):continue
            tr=T^B^(c>>6&1)
            f=times(times(2+T,2+(B^C)),shift[c] if C else c)
            y=times(2+tr,powpoly(f,8))
            z=patterns[1,'line'][pattern(y)][i]
            costs[hex(y)]=z
        assert len(costs)==(60 if row['r']==1 else 4)
        assert min(costs.values())==[[29,13,5],[36,16,6]][row['r']-1][row['m']]
        print(i,*(row[k]for k in 'mhtr'),row['a'],len(costs),min(costs.values()),max(costs.values()))
        out.append([i,costs])
    assert len({x for _,d in out for x in d})==60
    Path(__file__).with_name('incidence.json').write_bytes((json.dumps(out,separators=(',',':'))+'\n').encode())
if __name__=='__main__':check();possible()
