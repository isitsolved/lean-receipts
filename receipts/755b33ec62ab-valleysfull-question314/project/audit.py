from collections import Counter
from math import comb
from itertools import combinations
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run without -O")

def paths(n):
    def go(a,b,s):
        if not a and not b:
            yield tuple((p.count("U"),p.count("D")) for p in s.replace("DU","D U").split())
        if a:yield from go(a-1,b,s+"U")
        if b>a:yield from go(a,b-1,s+"D")
    yield from go(n,n,"")
def mark(p):
    z=[]; marks=[]
    for a,b in p:
        t=min(a,b)-1
        for _ in range(t):
            marks.append(len(z))
            z.append((1,1))
        z.append((a-t,b-t))
    return tuple(z),tuple(marks)
def inv(z,T):
    p=[];t=0
    for i,(a,b) in enumerate(z):
        if i in T:
            assert a==b==1
            t+=1
        else:p.append((a+t,b+t));t=0
    assert t==0
    return tuple(p)

def raw(p):
    return ''.join('U'*a+'D'*b for a,b in p)

def valleys(w):
    pts=[];h=0
    for x,c in enumerate(w,1):
        h+=1 if c=='U' else -1
        assert h>=0
        if w[x-1:x+1]=='DU':
            pts.append((x,h))
    assert h==0
    return pts

def eligible(v):
    seen={(0,0),*v}
    return [k for k,(x,y) in enumerate(v) if (x-2,y) in seen]

def jumps(p):
    return tuple(a-b for a,b in p if a!=b)

def profiles(m,budget,height=0):
    # All zero-free integer excursions with total rise m and bounded length
    if not m and not height:
        yield ()
    if budget:
        for x in range(-height,m+1):
            if x:
                for q in profiles(m-max(0,x),budget-1,height+x):
                    yield (x,)+q

lines=['n,paths,maximal,marked_maximal,profiles']
total=0
for n in range(1,12):
    f,h=Counter(),Counter()
    pf,ph=Counter(),Counter()
    seen=set()
    target=set()
    for p in paths(n):
        total+=1
        w=raw(p)
        v=valleys(w)
        j=len(v)
        i=sum(min(a,b) for a,b in p)-1
        d=jumps(p)
        assert i==n-1-sum(max(0,x) for x in d)
        f[i,j]+=1
        pf[d,j]+=1
        z,T=mark(p)
        assert (z,T) not in seen
        seen.add((z,T))
        wz=raw(z)
        vz=valleys(wz)
        assert 'UUDD' not in wz and len(wz)==2*n and jumps(z)==d
        assert set(T)<=set(eligible(vz)) and len(vz)==i and len(T)==i-j
        assert [x for k,x in enumerate(vz) if k not in T]==v
        assert inv(z,T)==p
        if 'UUDD' not in w:
            S=eligible(v)
            h[j,j-len(S)]+=1
            ph[d,j-len(S)]+=1
            for k in range(len(S)+1):
                for B in combinations(S,k):
                    assert mark(inv(p,B))==(p,B)
                    target.add((p,B))
    assert seen==target and len(seen)==comb(2*n,n)//(n+1)
    ds=set()
    for i in range(n):
        for d in profiles(n-1-i,i+1):
            ds.add(d)
            r=len(d)
            for j in range(i+1):
                assert pf[d,j]==comb(i,j)*comb(j+1,r)
                assert ph[d,j]==(comb(i,r) if j==r else 0)+(comb(i,j) if j+1==r else 0)
                assert pf[d,j]==sum(comb(i-k,i-j)*ph[d,k] for k in range(j+1))
                assert ph[d,j]==sum((-1)**(j-k)*comb(i-k,j-k)*pf[d,k] for k in range(j+1))
        for j in range(i+1):
            assert f[i,j]==sum(comb(i-k,i-j)*h[i,k] for k in range(j+1))
            assert h[i,j]==sum((-1)**(j-k)*comb(i-k,j-k)*f[i,k] for k in range(j+1))
    assert ds=={d for d,j in pf}
    lines.append(f'{n},{sum(f.values())},{sum(h.values())},{len(target)},{len(ds)}')
text='\n'.join(lines)+'\n'
file=Path(__file__).with_name('checks.csv')
if '--write' in sys.argv:
    file.write_bytes(text.encode('ascii'))
assert file.read_text(encoding='ascii')==text
print(text,end='')
print('All checks passed for',total,'paths.')

