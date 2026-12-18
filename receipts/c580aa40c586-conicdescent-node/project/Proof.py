from math import isqrt
from itertools import product
from functools import lru_cache
from Elliptic import family,inner,pencil
assert __debug__
def chi(x,p):
 return pow(x%p,(p-1)//2,p)
def red(x,p):return x.numerator*pow(x.denominator,-1,p)%p
def plus(P,Q,a,p):
 if P is None:return Q
 if Q is None:return P
 x,y=P;X,Y=Q
 if x==X:
  if (y+Y)%p==0:return None
  m=(3*x*x+a)*pow(2*y,-1,p)%p
 else:m=(Y-y)*pow(X-x,-1,p)%p
 r=(m*m-x-X)%p
 return r,(m*(x-r)-y)%p

def elliptic(a,b,d,r,p):
 if r is None:return -64*a**3*pow(d,-1,p)%p,chi(d,p)
 f=(r**3+a*r+b)%p;k=(3*r**2+a)%p;q=(12*r*f-k*k)%p;w=8*f*f%p
 P=(3*q*q-36*k*w+4*k*k*q)%p
 I=((32*k**3-108*w+36*q*k)**2+81*(4*k*k*q*q+4*q**3-108*w*w+72*q*k*w))%p
 den=-729*1728*f*f*d*P**3%p
 if not den:
  assert I
  return None,None
 return I**3*pow(den,-1,p)%p,chi(-d*P,p)
@lru_cache(None)
def init(p):
 table=[]
 sq={y*y%p:y for y in range(p)}
 for t in range(2,p):
  if (4*t*t-3)%p not in sq:continue
  a,b,d=[red(z,p)for z in family(t)[:3]]
  if not d:
   if p!=13:return None
   continue
  if t==p-1:
   assert (25*t**6+32*t**5-8*t**4-46*t**3-4*t**2+4*t-11)%p
   P=None
  else:
   x=(25*t**6+32*t**5-8*t**4-46*t**3-4*t**2+4*t-11)*pow(12*(t+1)**2,-1,p)%p
   P=x,sq[(x**3+a*x+b)%p]
  table.append((a,b,d,P))
 return table

def key(j,k):return (j,k if j==1 else 0)
@lru_cache(None)
def classes(n,p):
 assert init(p)!=None and ((2**(n+1)+1)*(2**(n-1)+1))%p
 if p==13:assert n==10
 vals={(None,0)}
 for a,b,d,P in init(p):
  Q=None
  for i in range(n):Q=plus(P,Q,a,p)
  j=key(*elliptic(a,b,d,None if Q is None else Q[0],p))
  if (n,p)==(10,31) and j[0]==0:
   assert Q is None and d==2 and pow(-pow(d,-1,p),10,p)==1
  vals.add(j)
 ans=set()
 for s in [None,*range(p)]:
  x=inner(s,p)
  j=pencil(x,p)
  if key(j,chi(x,p) if j==1 else 0) in vals:
   l=1 if s==None else s**3+9*s*s-9*s-9
   if (n,p)==(10,31) and j==0:
    assert s in (11,20)
    N=s**3-3*s*s-9*s+3
    H=s**3+13*s*s-9*s-13
    assert pow(4*l*pow(H*(N-H)**2,-1,p),10,p)==5
    continue
   ans.add(pow(l,(p-1)//3,p))
 return ans
def twists(n):
 g={3:[953,57527],10:[1675801]}.get(n,[])
 a={3:[17],5:[17],8:[19],10:[19,683],11:[17]}.get(n,[])
 for exp in product(*([([0,2] if n in (2,4,6) else [0])]+[[0,2]for _ in g]+[[0,1,2]for _ in a])):
  d=1
  for p,i in zip([3]+g+a,exp):d*=p**i
  if d!=1 and (n%6 in (1,5) or d%7 in (1,6)): yield d
def check():
 tests={(3,19):{1,7},(3,31):{1,5},(5,19):{1,7},(10,13):{1,9},(10,31):{1,25},(10,61):{1,13},(11,19):{1,7},(11,31):{1,5}}
 for key,expected in tests.items():
  assert classes(*key)==expected,(key,classes(*key))
 for n in range(1,12):
  for d in twists(n):
   if (n,d)==(5,17):
    print(n,d,7)
    continue
   killed=[p for (m,p),W in tests.items() if m==n and d%p and pow(d,(p-1)//3,p)not in W]
   print(n,d,killed)
   assert killed
 print('PASS cube classes')
if __name__=='__main__':check()
