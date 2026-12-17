"""Integer bounds for a trace-zero primitive point and its integral half-sum."""
from pathlib import Path
from math import isqrt,prod
import json
assert __debug__
def read():return json.loads(Path('pairs.json').read_bytes())['at2']
def capacities(row):
    return sorted([e for e,f,d in row for _ in range(f)],reverse=True)
def valuation(E,j):
    s=0
    for i,e in enumerate(E,1):
        s+=e
        if s>=j:return i
    raise AssertionError
def charge(v):
    # At least min(e,e') reciprocal-index contributions in each pair.
    return sum(i*e for i,e in enumerate(v))
def coefs(B,E):
    a=[(1,0,0),(0,1,0)]
    for j in range(2,74):
        bound=isqrt(B**j*73**(73-j)//(j**j*(73-j)**(73-j)))
        v=valuation(E,j)
        k=0
        while 3**k*2**v<=2*bound:k+=1
        a.append((bound,v,k))
    return a
def entry(i,row,reduced):
    m,h,t,r,a=[row[k]for k in ('m','h','t','r','a')]
    E,F=map(capacities,(row['point'],row['line']))
    c=len(E)
    assert c==len(F)==[9+(64>>m),9+(8>>m),2+(8>>m)][r]
    assert sum(E)==sum(F)==73
    rank=(35 if r==2 and m else 27) if reduced else 36
    l=c-1+rank
    s=a+2*l
    assert s<=(302 if reduced else 304)
    N=9541**72*73*2**s*157**32
    u,v=0,1789
    assert N<(v*1000)**72
    while v>u+1:
        j=(u+v)//2
        if N<(j*1000)**72:v=j
        else:u=j
    A,C=coefs(v,E),coefs(2*v,F)
    # Strictly smaller than this size suffices for centered lifting.
    ka,kb=[max(t[2]for t in V)for V in [A,C]]
    return dict(i=i,m=m,h=h,t=t,r=r,a=a,rank=rank,c=c,s=s,B=v,K=[ka,kb],
        index=[charge(E),charge(F)],point=A,line=C)
def table(reduced):
    return [entry(i,q,reduced)for i,q in enumerate(read()) if q['a']]
if __name__=='__main__':
    data=[table(k)for k in (False,True)]
    for q in data:
        print('maxima',max(t['B']for t in q),*[max(t['K'][j]for t in q)for j in range(2)])
    for p,q in zip(*data):
        if p['t'] and p['a']!=126:continue
        print(*(p[k]for k in ['a','m','h','r','c','s','B']),q['B'],p['K'],p['index'])
    Path('height.json').write_bytes((json.dumps(data,separators=(',',':'))+'\n').encode())
