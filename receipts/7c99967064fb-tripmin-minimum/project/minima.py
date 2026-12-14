"""Exact TRIP-Stern minima, Python 3.10+ standard library. Masks use little-endian coordinate bits."""
import itertools as it, json, csv, io, sys, math
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
base=Path(__file__).resolve().parent
perms={'e':(0,1,2),'12':(1,0,2),'13':(2,1,0),'23':(0,2,1),'123':(2,0,1),'132':(1,2,0)}
def perm(p,v): return tuple(v[i] for i in perms[p])
def compose(a,b): return next(p for p,r in perms.items() if r==perm(b,perms[a]))
def step(t,v,b,mask=False):
    s,a,c=t
    x,y,z=perm(s,v)
    return perm(c if b else a,(x if b else y,y if b else z,0 if mask else x+z))
def bits(i): return tuple((i>>j)&1 for j in range(3))
def pack(v): return sum(x<<j for j,x in enumerate(v))
def dfa(t): return [[pack(step(t,bits(i),b,True)) for b in (0,1)] for i in range(8)]
def trail(t,word):
    state=7
    table=dfa(t)
    for x in word:
        assert x in '01'
        state=table[state][int(x)]
    return [j+1 for j,v in enumerate(bits(state)) if v]
def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return a
def add(a,b):return trim(x+y for x,y in it.zip_longest(a,b,fillvalue=0))
def mul(a,b):
    v=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return trim(v)
def div(a,b):
    a=list(map(F,a));q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b);q[i]=a[-1]/b[-1]
        a=add(a,[0]*i+[-x*q[i] for x in b])
    return trim(q),a
def exact(a,b):
    q,r=div(a,b)
    assert not r and all(x==int(x) for x in q)
    return list(map(int,q))
def gcd(a,b):
    while b:a,b=b,div(a,b)[1]
    return exact(a,[a[0]])
def bez(p,q):
    a,b,u,v=[1],[],[],[1]
    f,g=p,q
    while g:
        w,r=div(f,g);f,g=g,r;w=[-x for x in w]
        a,u=u,add(a,mul(w,u));b,v=v,add(b,mul(w,v))
    assert len(f)==1
    def mod(x):return x.numerator*pow(x.denominator,-1,17)%17
    a,b=([mod(F(x)/f[0]) for x in t] for t in (a,b))
    c=exact(add(add(mul(a,p),mul(b,q)),[-1]),[17])
    return a,b,c
def det(T):
    # Newton identities for det(I-xT) on the seven nonempty masks.
    power=[[int(i==j) for j in range(8)] for i in range(8)]
    traces=[];d=[1]
    for k in range(1,8):
        power=[[power[a][j]+power[b][j] for j in range(8)] for a,b in T]
        traces.append(sum(power[i][i] for i in range(1,8)))
        c=-sum(a*b for a,b in zip(d,reversed(traces)))
        assert c%k==0
        d.append(c//k)
    return trim(d)
def raw(T,D,hits):
    v=[int(bool(i)) if hits else i.bit_count() for i in range(8)]
    cols=[]
    for _ in range(7):
        cols.append(v);v=[v[a]+v[b] for a,b in T]
    N=[trim(mul(v,D)[:7]) for v in zip(*cols)]
    for i,(a,b) in enumerate(T):
        assert N[i]==add(mul([cols[0][i]],D),[0]+add(N[a],N[b]))
    return N
def coeff(p,q,n):
    v=[]
    for i in range(n):
        v.append((p[i] if i<len(p) else 0)-sum(q[j]*v[i-j] for j in range(1,min(i+1,len(q)))))
    return v
pairs={};families={}
for a,b in it.product(perms,repeat=2):
    T=dfa(('e',a,b));D=det(T)
    row={'D':D,'T':T}
    for hits,kind in enumerate('CH'):
        N=raw(T,D,hits);g=gcd(N[7],D)
        p,q=exact(N[7],g),exact(D,g)
        tag=next((k for k,u in families.items() if u['P']==p and u['Q']==q),None)
        if not tag:
            tag=kind+str(1+sum(k[0]==kind for k in families))
            A,B,V=bez(p,q)
            families[tag]=dict(P=p,Q=q,A=A,B=B,V=V,order=len(q)-1,first=max(len(q)-1,len(p)))
        row[kind]=tag;row['N'+kind]=N
    pairs[a,b]=row

def maximum(a,b):
    if a=='12' or b=='13' or (a,b)==('123','e'):return 'Fibonacci'
    if a=='e' or b=='123' or (a,b)==('13','12'):return 'Narayana'
    if a in ('23','132') and b in ('23','132'):return 'Padovan'
    for i,rs in enumerate([(('13','e'),('123','12')),(('13','23'),('23','12')),
            (('13','132'),('132','12')),(('23','e'),('123','23')),(('123','132'),('132','e'))]):
        if (a,b) in rs:return 'A27148'+str(i+5)
    raise ValueError((a,b))

def states(T,moore):
    # Quotient of the reachable automaton by output-preserving equivalence.
    r={7}
    for _ in range(8):r.update({j for i in r for j in T[i]})
    lab={i:(i if moore else int(i>0)) for i in r}
    while True:
        sig={i:(lab[i],lab[T[i][0]],lab[T[i][1]]) for i in r}
        keys=sorted(set(sig.values()))
        if len(keys)==len(set(lab.values())):return len(keys)
        lab={i:keys.index(sig[i]) for i in r}

def table():
    for t in it.product(perms,repeat=3):
        s,l,r=t
        a,b=compose(l,s),compose(r,s)
        row=pairs[a,b]
        T=dfa(t)
        yield dict(sigma=s,tau0=l,tau1=r,p=a,q=b,C=row['C'],H=row['H'],
          Q20=int(a in ('e','132') and b in ('123','132')),maximum=maximum(a,b),
          joint_from_6=int(maximum(a,b)=='Fibonacci'),DFA_states=states(T,False),
          Moore_states=states(T,True),**{'s'+str(i)+'b'+str(j):T[i][j] for i in range(8) for j in range(2)})
def files():
    rows=list(table()); out=io.StringIO()
    w=csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator='\n');w.writeheader();w.writerows(rows)
    return {'maps.csv':out.getvalue(),'fractions.json':json.dumps(families,indent=2)+'\n',
          'witnesses.json':json.dumps({a+','+b:u for (a,b),u in pairs.items()},indent=1)+'\n'}
def weights(T,n,hits):
    v=[int(bool(i)) if hits else i.bit_count() for i in range(8)]
    yield v
    for _ in range(n):
        v=[v[a]+v[b] for a,b in T]
        yield v
def locate(t,n,k,hits=False):
    """One-based rank in level order, then coordinate order, using completion counts."""
    T=dfa(t);W=list(weights(T,n,hits));u=7;word=''
    if not 1<=k<=W[n][u]:raise ValueError('rank outside this level')
    for j in reversed(range(n)):
        l,r=T[u];left=W[j][l]
        if k<=left:u=l;word+='0'
        else:u=r;k-=left;word+='1'
    coords=[j+1 for j,x in enumerate(bits(u)) if x]
    return word,coords if hits else [coords[k-1]]
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='regenerate the three data files')
    parser.add_argument('--map',nargs=3,choices=list(perms),default=['e','e','123'],metavar=('S','A','B'))
    parser.add_argument('--level',type=int,default=10)
    parser.add_argument('--word',help='explicit path in chronological order')
    parser.add_argument('--rank',type=int,help='one-based position among all minima')
    parser.add_argument('--nodes',action='store_true',help='rank vertices instead of coordinates')
    opts=parser.parse_args()
    if opts.write:
        for path,data in files().items():(base/path).write_bytes(data.encode())
    if opts.level<0:parser.error('level must be nonnegative')
    t=opts.map;n=opts.level;s,a,b=t;r=pairs[compose(a,s),compose(b,s)]
    if opts.word is not None:
        if set(opts.word)-set('01'):parser.error('expected a binary word')
        print('coordinates:',trail(t,opts.word))
    else:
        for k in 'CH':
            f=families[r[k]]
            print(k,r[k],coeff(f['P'],f['Q'],n+1)[-1])
        if opts.rank is not None:
            word,coords=locate(t,n,opts.rank,opts.nodes)
            print('path:',word,'coordinates:',coords,'level positions:',[3*int(word or '0',2)+j for j in coords])

