"""Exact checks for odd-square propagation. Run with Python 3.10+ and assertions."""
import csv, hashlib, io, sys
from pathlib import Path
from itertools import permutations
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def sep(n):
 if n==1:return {(0,)}
 return {a+tuple(i+j for j in b) if s else tuple(n-i+j for j in a)+b for i in range(1,n) for a in sep(i) for b in sep(n-i) for s in (0,1)}
def sim(p):
 n=2*len(p)-1
 w=n+2
 mask=((1<<n)-1)*((1<<(w*n))-1)//((1<<w)-1)
 a=sum(1<<(2*x+2*y*w) for x,y in enumerate(p))
 t=0
 while a!=mask:
  u,d,l,r=a<<w,a>>w,a<<1,a>>1
  b=a | (mask & ((u&d)|(l&r)|((u|d)&(l|r))|((u<<1)&(d>>1))|((u>>1)&(d<<1))))
  assert b!=a
  a=b;t+=1
 return t
@lru_cache(None)
def comb(n,s):
 if n==2:return {(0,1)} if s else {(1,0)}
 return {q for p in comb(n-1,not s) for q in (((0,)+tuple(x+1 for x in p),p+(n-1,)) if s else ((n-1,)+p,tuple(x+1 for x in p)+(0,)))}

def direct(p):
 n=2*len(p)-1
 board={(i,j) for i in range(n) for j in range(n)}
 live={(2*i,2*j) for i,j in enumerate(p)}
 t=0
 while live!=board:
  add=set()
  for x,y in board-live:
   if ((x+1,y) in live)+((x-1,y) in live)+((x,y+1) in live)+((x,y-1) in live)>=2 or any((x+1,y+z) in live and (x-1,y-z) in live for z in [1,-1]):add.add((x,y))
  if not add:return None
  live.update(add)
  t+=1
 return t
def children(p):
 n=len(p)
 if p[0]>p[-1]:p=tuple(n-1-x for x in p)
 start=0
 for i in range(1,n+1):
  if max(p[:i])==i-1:
   yield tuple(x-start for x in p[start:i])
   start=i
@lru_cache(None)
def cost(p):
 if len(p)==1:return 0
 return max(map(cost,children(p)))+2*len(p)-1

def distribution(N):
 # cumulative counts of unsigned trees. A forest of >=2 trees of height
 # at most h is a tree after attaching its parent at cost 2*n-1.
 T=N*N-1
 c=[[0]*(T+1) for _ in range(N+1)]
 c[1]=[1]*(T+1)
 for h in range(T+1):
  f=[1]
  for n in range(1,N+1):
   f.append(sum(c[j][h]*f[n-j] for j in range(1,n+1)))
   dest=h+2*n-1
   if n>1 and dest<=T:c[n][dest]=f[n]-c[n][h]
 for n in range(2,N+1):
  yield n,{t:2*(c[n][t]-c[n][t-1]) for t in range(1,n*n) if c[n][t]!=c[n][t-1]}

def as_csv(rows):
 f=io.StringIO()
 csv.writer(f,lineterminator='\n').writerows(rows)
 return f.getvalue().encode('ascii')

def evidence():
 assert __debug__, 'Do not disable assertions'
 headers=['leaves','side','total','support','min','max','fastest','slowest','time_sum','time_sq_sum']
 rows=[headers]
 dist=[['leaves','time','signed_count']]
 checked=[['leaves','number','direct_permutations_checked','digest_sha256']]
 goal={0}
 R=[1]
 for n,c in distribution(48):
  k=n-1
  R.append(R[-1]+sum(R[i]*R[-1-i] for i in range(k)))
  assert min(c)==2*n-1 and max(c)==n*n-1 and c[min(c)]==2 and c[max(c)]==2**k
  assert sum(c.values())==R[k] and min(c.values())>0
  assert set(c)=={x+2*n-1 for x in goal}
  if n>=8:
   holes=set(range(min(c),max(c)+1))-c.keys()
   assert holes=={min(c)+i for i in [1,2,4,6]}|{max(c)-i for i in [1,2,4,6]}
  goal |= {x+2*n-1 for x in goal}
  rows.append([n,2*n-1,R[k],len(c),min(c),max(c),c[min(c)],c[max(c)],
               sum(t*v for t,v in c.items()),sum(t*t*v for t,v in c.items())])
  dist.extend((n,t,v) for t,v in c.items())
  if n>9: continue
  d={p:sim(p) for p in sorted(sep(n))}
  assert all(t==cost(p) for p,t in d.items())
  assert Counter(d.values())==c
  assert {p for p,t in d.items() if t==min(c)}=={tuple(range(n)),tuple(reversed(range(n)))}
  assert {p for p,t in d.items() if t==max(c)}==comb(n,True)|comb(n,False)
  brute=0
  if n<=6:
   # All permutations, including nonseparable failures.
   for p in permutations(range(n)):
    assert direct(p)==d.get(p)
    brute+=1
  digest=hashlib.sha256(as_csv([(*p,t) for p,t in d.items()])).hexdigest()
  checked.append([n,len(d),brute,digest])
 assert sum(x[1] for x in checked[1:])==52464
 return {'summary.csv':as_csv(rows),'times.csv':as_csv(dist),'direct.csv':as_csv(checked)}

if __name__=='__main__':
 for name,data in evidence().items():
  if sys.argv[1:]==['--write']:Path(name).write_bytes(data)
  assert Path(name).read_bytes()==data
  print(name,len(data),hashlib.sha256(data).hexdigest())

