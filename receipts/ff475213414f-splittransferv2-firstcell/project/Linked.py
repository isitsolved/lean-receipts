"""Residue pairs of a point generator and its incidence sum at r>0."""
from Incidence import rows,patterns,times,powpoly,pattern,Path,product,json
from RealSearch import div,read
def enumeration():
    primes=[p for p in range(128,256)if all(div(p,q)[1]for q in range(2,16))]
    D=primes+[powpoly(2,7),powpoly(3,7)]
    shift={}
    for c in D:
        a=0
        for i in range(8):
            if (c>>i)&1:a^=powpoly(3,i)
        assert a in D
        shift[c]=a
    totals=[]
    for i,r in enumerate(rows):
        if not r['r']:continue
        n=8>>r['m']
        degree=1<<r['t']
        F=[2,3] if degree==1 else [4,5,7]
        Fs={1}
        for _ in range(n//degree):Fs={times(u,v)for u in Fs for v in F}
        out=set()
        for T,B,c,R in product(range(2),range(2),D,Fs):
            if r['r']==2 and c!=powpoly(2+B,7):continue
            C=(R>>(n-1)&1) if r['m']==0 else 0
            tr=T^B^(c>>6&1)
            alpha=times(times(times(2+T,2+B),c),powpoly(R,8<<r['m']))
            f=times(times(2+T,2+(B^C)),shift[c] if C else c)
            beta=times(2+tr,powpoly(f,8))
            assert i in patterns[1,'point'][pattern(alpha)]
            assert i in patterns[1,'line'][pattern(beta)]
            out.add((alpha,beta))
        print(i,*(r[k]for k in 'mhtr'),len(out),len({x for x,y in out}),len({y for x,y in out}))
        totals.append((i,out))
    for real in [False,True]:
        s=set.union(*(out for i,out in totals if not real or rows[i]['a']>=152))
        X={x for x,y in s}; Y={y for x,y in s}
        print('real',real,len(s),len(X),len(Y))
        if real:
            assert len(s)==len(X)==480 and len(Y)==60
            expect=read('real-masks.json')['point']
            assert {hex(x)for x in X}==set(expect)
            for x,y in s:
                assert {str(i) for i,out in totals if rows[i]['a']>=152 and (x,y) in out} == set(expect[hex(x)])
                R=1
                for p in [2,3,7]+primes:
                    n=0
                    while True:
                        z,j=div(x,p)
                        if j:break
                        n+=1;x=z
                    R=times(R,powpoly(p,n%16))
                assert R.bit_length()==10 and y==times(2+((R>>8)&1),powpoly(R,8))
                assert x==1
            Path(__file__).with_name('linked-real.json').write_bytes((json.dumps({hex(x):hex(y)for x,y in sorted(s)},separators=(',',':'))+'\n').encode())
        else:
            assert (len(s),len(X),len(Y))==(1324,1124,60)
    Path(__file__).with_name('linked.json').write_bytes((json.dumps([[i,[[hex(x),hex(y)]for x,y in sorted(out)]]for i,out in totals],separators=(',',':'))+'\n').encode())
if __name__=='__main__':enumeration()
