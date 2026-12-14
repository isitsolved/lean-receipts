"""Independent exact check. Standard Python 3, no downloads or input files.
Run python verify.py [N] with N >= 1000. Use --seeds to print initial data.
"""
import argparse
from bisect import bisect_left
from itertools import product

PERMS = {0:(0,1,2), 12:(1,0,2), 13:(2,1,0), 23:(0,2,1),
         123:(2,0,1), 132:(1,2,0)}
ROWS = {
    "A271485": [(13,0),(123,12)],
    "Narayana": [(13,12)],
    "A271486": [(13,23),(23,12)],
    "A271487": [(13,132),(132,12)],
    "A271488": [(23,0),(123,23)],
    "Padovan": list(product((23,132),repeat=2)),
    "Fibonacci": [(123,0)],
    "A271489": [(123,132),(132,0)],
}
D = (2,1,2,1,1,2,4,1,1,3,3,1,1,2)
# Starting endpoint, chronological blocks with run variables a,b,c,d,
# and the order in which to distribute the remainder.
PATTERNS = [
    (0,"aAb","a"),
    (7,"aB",""),
    (0,"BaBbB","a"),
    (3,"Aa",""),
    (0,"a",""),
    (7,"aBbB","a"),
    (0,"aAbAcAd","adb"),
    (3,"a",""),
    (0,"aB",""),
    (3,"AaAbAc","cb"),
    (0,"aAbAc","ac"),
    (7,"a",""),
    (0,"BaB",""),
    (3,"AaAb","b"),
]

def perm(p,v):
    return tuple(v[i] for i in PERMS[p])

def children(pair,v):
    a,b,c=v
    return perm(pair[0],(b,c,a+c)),perm(pair[1],(a,b,a+c))

def frontier(points):
    # Decreasing first coordinate. A skyline in the last two coordinates
    # suffices to test each subsequent point for dominance.
    seen_b,seen_c=[],[]
    for a,b,c in sorted(points,reverse=True):
        j=bisect_left(seen_b,-b)
        if j and seen_c[j-1]>=c:
            continue
        if j<len(seen_b) and seen_b[j]==-b and seen_c[j]>=c:
            continue
        k=bisect_left(seen_c,c+1)
        seen_b[j:k],seen_c[j:k]=[-b],[c]
        yield a,b,c

def maxima(pair,n):
    row=[(1,1,1)]
    values=[1]
    for _ in range(n):
        row=list(frontier({w for v in row for w in children(pair,v)}))
        values.append(max(map(max,row)))
    return values

def trace(n,a=103,b=83):
    # Newton sums for X^3 - a X^2 + b X - 1.
    t=[3,a,a*a-2*b]
    for _ in range(3,n+1):
        t.append(a*t[-1]-b*t[-2]+t[-3])
    return t[n]

def polynomial(d):
    # Symmetric-power characteristic polynomial in ascending degree.
    c=[1]
    p=[0]
    for i in range(1,(d+1)*(d+2)//2+1):
        a,b=trace(i),trace(i,83,103)
        h=[1,a,a*a-b]
        for j in range(3,d+1):
            h.append(a*h[-1]-b*h[-2]+h[-3])
        p.append(h[d])
        q=-sum(p[i-j]*c[j] for j in range(i))
        assert q%i==0
        c.append(q//i)
    return c[::-1]

def matrix_value(n):
    j=n%14
    e,w,order=PATTERNS[j]
    q,r=divmod(n-4-e-10*w.count('A')-18*w.count('B'),14)
    assert r==0
    k,r=divmod(q,D[j])
    assert k>=0
    v={0:(1,1,1),3:(2,3,3),7:(8,11,11)}[e]
    for c in w:
        for _ in range(1 if c in 'AB' else k+int(c in order[:r])):
            # Directly apply the underlying binary word. No matrix table.
            for digit in '01'+'0011'*{'A':2,'B':4}.get(c,3):
                v=children((13,23),v)[int(digit)]
    a,b,c=v
    return 2*a+b+3*c

def residual(name,m,n):
    if name=='Narayana':return m[n]-m[n-1]-m[n-3]
    if name=='Padovan':return m[n]-m[n-2]-m[n-3]
    if name=='Fibonacci':return m[n]-m[n-1]-m[n-2]
    if name=='A271485':return m[n]-2*m[n-2]-m[n-4]+m[n-6]
    if name=='A271487':return m[n]-2*m[n-3]-2*m[n-6]-m[n-9]
    if name=='A271488':return m[n]+15*m[n-16]+4*m[n-36]-4*m[n-4]-15*m[n-24]-m[n-40]
    if name=='A271489':return m[n]-2*m[n-3]-m[n-6]-m[n-9]
    raise ValueError(name)

def audit(N,seeds):
    assert N>=1000
    seen=set()
    starts={'Narayana':3,'Padovan':3,'Fibonacci':2,'A271485':6,'A271487':10,
            'A271488':56,'A271489':14}
    first=set()
    for name,pairs in ROWS.items():
        m=maxima(pairs[0],N)
        for pair in pairs:
            if pair!=pairs[0]:
                assert maxima(pair,N)==m
            for k in PERMS:
                inv=tuple(PERMS[k].index(i) for i in range(3))
                key=(k,*(tuple(PERMS[p][i] for i in inv) for p in pair))
                assert key not in seen
                seen.add(key)
            row=[(1,1,1)]
            for j in range(12):
                assert m[j]==max(map(max,row))
                row=[w for v in row for w in children(pair,v)]
        first.add(tuple(m[:8]))
        print(name,m[:11])
        if name=='A271486':
            polys={d:polynomial(d) for d in range(1,5)}
            for d,co in polys.items():
                print('stride',14*d,'coefficients',co)
            for n in range(100,N+1):
                assert matrix_value(n)==m[n],n
            bad=[]
            for n in range(N+1):
                d=D[n%14]
                co=polys[d]
                if n+14*d*(len(co)-1)<=N and sum(a*m[n+14*d*i] for i,a in enumerate(co)):
                    bad.append(n)
            assert bad==[0,1,2,3,5,6,9,10,12,16,20,23],bad
            print('exceptional window starts',bad)
            if seeds:
                for j,d in enumerate(D):
                    for q in range(24,24+14*d):
                        if q%14==j:
                            print('start',q,'stride',14*d,
                                  [m[q+14*d*i] for i in range(len(polys[d])-1)])
        else:
            assert all(residual(name,m,n)==0 for n in range(starts[name],N+1))
            if name in ('A271487','A271488','A271489'):
                assert residual(name,m,starts[name]-1)!=0
            if seeds:print('seeds',m[:starts[name]])
    assert len(seen)==96 and len(first)==8
    print('OK: 96 maps, 8 distinct sequences. All representatives checked through',N)

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('N',type=int,nargs='?',default=1000)
    args.add_argument('--seeds',action='store_true')
    ns=args.parse_args()
    audit(ns.N,ns.seeds)

