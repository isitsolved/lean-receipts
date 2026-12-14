"""Run with Python 3.10+ and assertions enabled. No third-party packages."""
from data216 import build, mul, div, gcdmod, expand
from verify import PERMS, ROWS, perm, children, maxima, trace, polynomial
from maxima import maximum
from fractions import Fraction as F
from decimal import Decimal as Dec, getcontext
from itertools import product, combinations
from pathlib import Path
import json, csv, io

if not __debug__:
    raise RuntimeError("Run without -O")
getcontext().prec=60
spec={
    'Fibonacci':(1,[1,-1,-1]),
    'Narayana':(1,[1,-1,0,-1]),
    'Padovan':(1,[1,0,-1,-1]),
    'A271485':(2,[1,-2,-1,1]),
    'A271486':(14,[1,-103,83,-1]),
    'A271487':(3,[1,-2,-2,-1]),
    'A271488':(4,[1,-4,1]),
    'A271489':(3,[1,-2,-1,-1])}
def principal(p,x):
    a=0
    for v in p:a=a*x+v
    return a
def interval(p,h):
    # Enclose the positive per-level rate within 10^(-32).
    den=10**32
    lo,hi=den,2*den
    while hi-lo>1:
        m=(lo+hi)//2
        if principal(p,F(m,den)**h)>0:hi=m
        else:lo=m
    l,u=F(lo,den),F(hi,den)
    assert principal(p,l**h)<0<principal(p,u**h)
    return l,u
def poly_bounds(p,l,u):
    # Natural interval extension, valid for 0 <= l <= u
    L=H=0
    for x in reversed(p):
        L,H=x+min(L*l,L*u),x+max(H*l,H*u)
    return L,H
def digits(x,t=16):
    return format(Dec(x.numerator)/Dec(x.denominator),'.'+str(t)+'f')
def csvtext(rows):
    a=io.StringIO()
    csv.writer(a,lineterminator='\n').writerows(rows)
    return a.getvalue()
def growth(data):
    out=[['family','h','r','lambda','alpha','C_r','formula']]
    for name,(h,d) in spec.items():
        P,Q=(data[name][x] for x in ('P','Q'))
        q=Q[::h]; assert expand(q,h)==Q
        rest=div(q,d)
        R={'A271486':35,'A271488':2}.get(name,1)
        assert sum(F(abs(x),R**j) for j,x in enumerate(rest) if j)<1
        l,u=interval(d,h)
        assert l**h>R
        der=[i*x for i,x in enumerate(q)][1:]
        assert len(gcdmod(q,der,17))==1
        L,U=1/u**h,1/l**h
        dl,du=poly_bounds(der,L,U)
        assert dl<=du<0
        vals=[]
        for r in range(h):
            a,b=poly_bounds(P[r::h],L,U)
            assert 0<a<=b
            lo,hi=l**h*a/(-dl*u**r),u**h*b/(-du*l**r)
            assert 0<lo<=hi and digits(lo)==digits(hi)
            vals.append((lo,hi))
            out.append([name,h,r,digits(l),digits(l**h),digits(lo),'m_n ~ C_r lambda^n'])
            assert digits(l)==digits(u) and digits(l**h)==digits(u**h)
        for k in range(1,h):
            assert any(vals[j][1]<vals[(j+k)%h][0] for j in range(h))
        print(name,'order',len(Q)-1,'first',len(P),'growth',digits(l),'period',h)
    return csvtext(out)
def all_maps(data):
    rows=[['sigma','tau0','tau1','p','q','family','order','first','h']]
    seen=set()
    counts={k:0 for k in ROWS}
    sample=(2,3,7)
    for p,q in product(PERMS,repeat=2):
        names=[name for name,ps in ROWS.items() if (p,q) in ps]
        if names:name,=names
        elif p==12 or q==13:name='Fibonacci'
        else:
            assert p==0 or q==123
            name='Narayana'
        m=maxima((p,q),128)
        assert all(m[i]==maximum(name,i) for i in range(len(m)))
        for s in PERMS:
            def translated(a):
                inv=tuple(PERMS[s].index(i) for i in range(3))
                v=tuple(PERMS[a][i] for i in inv)
                return next(x for x in PERMS if PERMS[x]==v)
            a,b=translated(p),translated(q)
            assert (s,a,b) not in seen
            seen.add((s,a,b))
            assert tuple(perm(s,w) for w in children((a,b),perm(s,sample)))==children((p,q),perm(s,sample))
            rows.append([s or 'e',a or 'e',b or 'e',p or 'e',q or 'e',name,data[name]['order'],data[name]['first'],spec[name][0]])
            counts[name]+=1
    assert seen==set(product(PERMS,repeat=3))
    assert [counts[n] for n in spec]==[72,60,24,12,12,12,12,12]
    print('216 distinct triples',counts)
    return csvtext(rows)
def universal(data):
    # All pairwise GCDs over F_17. The unique overlap also divides both over Z.
    common=[1,0,-1]
    for i,j in combinations(data,2):
        a,b=data[i]['Q'],data[j]['Q']
        g=gcdmod(a,b,17)
        if {i,j}=={'A271486','A271488'}:
            assert len(g)==3
            div(a,common);div(b,common)
        else:assert len(g)==1
    q=div(reduce_product(v['Q'] for v in data.values()),common)
    assert len(q)==1079
    last=max(len(mul(v['P'],div(q,v['Q']))) for v in data.values())
    assert last==1102
    print('Common order',len(q)-1,'first output',last)
def reduce_product(g):
    a=[1]
    for v in g:a=mul(a,v)
    return a
def mixed(i):
    return div(polynomial(i)[::-1],[1,-trace(i),trace(i,83,103),-1])
def check(data,phases):
    q=polynomial(1)[::-1]
    assert data['A271486']['Q']==expand(mul(q,mul(expand(mixed(3),3),expand(mixed(4),4))),14)
    for v in phases:
        d=v['d']
        assert v['den']==mul(q,expand(mixed(d),d))
        assert len(gcdmod(v['num'],v['den'],17))==1
    for name,v in data.items():
        s=maxima(ROWS[name][0],1150)
        assert all(maximum(name,i)==a for i,a in enumerate(s))
        p,q=v['P'],v['Q']
        assert mul(q,s)[:len(s)]==p+[0]*(len(s)-len(p))
        assert len(gcdmod(p,q,17))==1
        assert len(gcdmod(q,[i*x for i,x in enumerate(q)][1:],17))==1
    print('Tree, calculator, and all eight fractions agree through 1150')
def output(file,txt,write):
    f=Path(file)
    if write:f.write_text(txt,encoding='utf-8',newline='\n')
    assert f.read_text(encoding='utf-8')==txt
if __name__=='__main__':
    import sys
    write='--write' in sys.argv
    data,phases=build()
    assert json.loads(Path('coefficients.json').read_text(encoding='utf-8'))==dict(families=data,phases=phases)
    universal(data)
    output('growth.csv',growth(data),write)
    output('maps216.csv',all_maps(data),write)
    check(data,phases)
    print('All checks passed')

