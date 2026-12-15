"""Rigorous mixed-boundary gap certificate. CPython 3.11+. All bounds are integer."""
import sys,time
from itertools import accumulate
P=112
L=1<<P
def up(a,b):return -((-a)//b)
def response(m,b,db,s=None):
    # Scaled point iterates, verified against every coefficient in the box.
    # s=None computes Y. Otherwise output R in units of 2^shift / 2^N.
    f=b[1];nz=[(k,b[k]) for k in range(3,m) if b[k]]
    B=list(accumulate(b[:m]));B+=[B[-1]]
    assert 5*m*sum(b[:m]+[db])<=7*L
    U=B[-1]+db;V=sum(k*x for k,x in enumerate(b[:m]))+m*db
    assert 10*m*(2*U*V+3*U*U)<=L*L
    if s is None:
        init=B;gf=[0]+[f]*m+[0]
    else:
        init=[0]+s+[sum(s)];gf=[0]*(m+2);gf[1]=gf[m]=s[0]
    a=list(accumulate(init));g=gf[:]
    for step in range(80):
        T=a[m]
        # w[j] equals prefix ending at <=j, padded for indices <=0
        w=[0,0]+a
        h=[0]+[gf[i]+((f*(w[i-1]+w[m-i]-T+g[i-1]+g[i+1]))>>P) for i in range(1,m+1)]+[0]
        z=[0]+[init[i]-gf[i]+h[i]+(((B[i]-f)*(w[m-i]-T))>>P) for i in range(1,m+1)]
        for k,r in nz:
            for j in range(k+3,m+1):z[j]+=(r*a[j-k-2])>>P
        v=list(accumulate(z))
        diff=max(max(abs(x-y) for x,y in zip(a,v)),max(abs(x-y) for x,y in zip(g,h)))
        if diff<=m*m+5:
            norm=max(max(map(abs,a)),max(map(abs,g)))
            err=5*(diff+m*(len(nz)+2)+up(5*m*db*norm,L)+(m*db if s is None else 0))
            return a,g[1],err
        a,g=v,h
    raise ArithmeticError(m)
def certify(h,verbose=False):
    N=6*h+256;T=1<<N
    # t in [h-2^-100,h], notation t=num/den
    den=1<<100
    pairs=[(h*den,False),(h*den-1,True)]
    data=[]
    for num,upper in pairs:
        rnd=up if upper else int.__floordiv__
        B=[0]*(h+1);B[1]=rnd(T*den,num-den)
        E=[0]*(h+2);E[0]=E[-1]=rnd(T*den,num)
        data.append((B,E,0))
    for m in range(3,h+1):
        b=[r>>(N-P) for r in data[0][0][:m]]
        db=sum(up(r,1<<(N-P)) for r in data[1][0][:m])-sum(b)
        if m<h:
            y,y1,ye=response(m,b,db)
            assert y[m]+ye<L and min(y1,min(y[1:]))>ye
        out=[]
        for d,(num,upper) in enumerate(pairs):
            B,E,old=data[d]
            sign=1 if upper else -1
            rnd=up if upper else int.__floordiv__
            s=[B[j]*E[m-j-2] for j in range(1,m)]
            s[0]+=B[1]*old
            shift=sum(s).bit_length()-N-P
            assert shift>=0
            s=[rnd(x,1<<(N+shift)) for x in s]
            r,r1,re=response(m,b,db,s)
            assert r[m]>re
            if m==h:
                assert (10*sum(s)<<shift)*den*h<T
                # Restore signed S bounds at fixed b by positivity of r_cont.
                out.append((r[m]+sign*re)<<shift)
                continue
            def entry(x,z):
                return max(0,(x+sign*re+rnd((r[m]+sign*re)*(z+sign*ye),L-y[m]-sign*ye)))<<shift
            A=entry(r[m],y[m])
            B[m]=rnd(A*num,num-m*den)
            for i in range(1,m):E[i]+=entry(r[i],y[i])
            data[d]=(B,E,entry(r1,y1))
        if m<h:
            l,u=data[0][0][m],data[1][0][m]
            assert l<=u and 10**12*(u-l)<l,(m,h,(u-l)/max(1,l))
            if verbose and m%100==0:print(h,m,(u-l)/l,flush=True)
    lo,hi=out
    assert 0<lo<=hi and hi*h*den<T and (hi-lo)*10**12<lo
    return (h,N,lo*(h*den-1)//den,hi*h)
if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    for s in sys.argv[1:]:
        st=time.time()
        h,N,x,y=certify(int(s),True)
        from pathlib import Path
        path=Path(f'cert{h}.txt')
        if path.exists():assert list(map(int,path.read_text().split()))==[h,N,x,y]
        else:path.write_text(f'{h} {N} {x} {y}\\n'.replace('\\n','\n'))
        print(h,'OK',time.time()-st,(y-x)/x,flush=True)

