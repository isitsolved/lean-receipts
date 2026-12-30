"""Exact rational audit of the 16-row certificate at c=2.
The polynomials are reconstructed by interpolation. Lean instead uses
integer products of homogeneous forms. No numerical libraries are needed.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import floor
import json
R=F
base=Path(__file__).resolve().parent
def tab(file='box6.json'):
 g=json.loads((base/file).read_text('utf8'))
 return [[F(x,g['scaled']) for x in row] for row in g['boxes']],g['nx'],g['prev']
def wr(q):return [tuple(v) for v in [q[0:2],q[2:4],q[4:6]]]
def right(q):return [tuple(v) for v in [q[6:8],q[8:10],q[10:12],q[12:14]]]
def checkform(v,n,d,bb,start=''):
 for i,(l,h) in enumerate(bb):
  v[start+str(i)+'L']=n[i]-l*d
  v[start+str(i)+'H']=h*d-n[i]
def checkA(y,u,inp,e,pr):
 v={}
 p=8+u*(8-pr)
 v['p']=p-3;v['ay']=p+y
 v['m0']=y*p-1-inp[14]*(p+y);v['m1']=inp[15]*(p+y)-y*p+1
 dy=1+y*y;S=2*(2-y)*(p-3);T=(2*y*y-5*y+7)*(p-3)+5*((y-1)**2+4)
 checkform(v,[S,T,T-3*S],dy*(p-3),wr(e),'A')
 return v
def checkZ(z,e,o,m):
 v={}
 h=z+2;d=(3-m)*z+3*m+1;n=(2*m-1)*z+4*m-7
 v['D']=d;v['h']=h;v['mz']=m+z
 a=1+z*z;b=2*h
 checkform(v,[a*d,b*n+6*a*d,b*n,b*n-4*a*d],b*d,right(e),'E')
 S=a*d;T=2*b*d+a*(n+2*d)
 checkform(v,[S,T,T-3*S],b*d,wr(o),'O')
 return v
def checkB(z,t,o,m):
 v={}
 H=z+2;I=m+z;K=8*I-z*m+1;J=H*I;Y=2+t*H
 W=5*J+(Y-2)*K
 L=5*(4*J+(Y-1)*(K-J))-4*W;D=2*W
 v['den']=W
 E=1+Y*Y;T=2*(2-Y)
 checkform(v,[T*D,L*E+6*T*D,L*E,L*E-4*T*D],E*D,right(o),'B')
 return v
@lru_cache(None)
def mat(deg):
 from math import factorial
 # evaluation at i/n i=0..deg -> Bernstein basis coeff, scaled by n!
 # solve using exact fractions
 n=deg
 if n==0:return [[1]]
 a=[[F(i**j*(n-i)**(n-j),n**n) for j in range(n+1)]+[F(int(i==j)) for j in range(n+1)] for i in range(n+1)]
 for j in range(n+1):
  b=a[j][j];a[j]=[q/b for q in a[j]]
  for i in range(n+1):
   if i!=j:a[i]=[q-a[i][j]*r for q,r in zip(a[i],a[j])]
 return [[v*factorial(n) for v in row[n+1:]]for row in a]
rows,nx,prev=tab()
K=100000
def faces(r,k):
 out=[]
 for a,b,i in ([(1,0,2),(0,1,0),(1,-3,4)] if k=='A' else [(1,0,10),(0,1,6),(1,6,8),(1,-4,12)]):
  out.extend([(a,b,r[i]),(-a,-b,-r[i+1])])
 return out
def U(y):return 2*(2-y)/(1+y*y)
def V(z):return (1+z*z)/(2*(z+2))
def E(z,m):return ((2*m-1)*z+4*m-7)/((3-m)*z+3*m+1)
def b(y,z):return (y*z-1)/(y+z)
def w(u):return 2/(1+u)
def split(A,qprev):
 u,y,z,t=A
 p=8+u*(8-qprev)
 m=b(y,p)
 q=b(m,z)
 J=(8-q)/(z+2);ny=2+t*(z+2)
 ze=E(z,m);yo=2+V(z)*(ze+2)
 zo=-2+R(5,2)*(4+(ny-1)*(J-1))/(5+(ny-2)*J)
 return q,(U(y),-E(-y,m),ze,V(z)),(V(z),yo,zo,U(ny))
def check(n=64):
 S={};Q={1:R(29,28)}
 S[2]=(R(-1,5),R(4,3),R(27,11),R(5,12))
 y3=2+S[2][3]*(S[2][2]+2); b3=R(29,48); z3=(1+y3*b3)/(y3-b3)
 S[3]=(S[2][3],y3,z3,U(S[2][1]))
 B={1:R(1)};W={}
 for i in range(2,n+1):
  Q[i],S[2*i],S[2*i+1]=split(S[i],Q[i-1])
  u,y,z,t=S[i]
  B[i]=b(y,z);W[i]=w(u)
  assert t==S[i+1][0] and S[i+1][1]==2+t*(z+2)

  if i>=3:
   h=i//2
   alpha=(W[h]-1-B[h]) if i%2==0 else (1+B[h]-W[h+1])
   v=W[h]*(2-W[h]) if i%2==0 else -(1+B[h]**2)
   assert W[i]*B[i]-(2-W[i])*B[i-1]==-alpha
   assert (2-W[i])*W[i-1]*(1+B[i-1]**2)==-v
 return S,Q

def initialize():
    S,Q=check(39)
    inv=[]
    last=None
    for j in range(2,40):
        u,y,z,t=S[j]
        p=8+u*(8-Q[j-1])
        m=b(y,p)
        if j<20:
            assert min(1+u,1+t,y+z,z+2,p-3,y+p,m+z,3-Q[j],5+t*(8-Q[j]))>F(3,4)
        else:
            i=2*(j%8)-j%4
            if last is not None: assert last in prev[i]
            last=i
            a=rows[i]
            slack=min(min(v-a[2*k],a[2*k+1]-v) for k,v in enumerate(
                [u,y,y-3*u,t,z+6*t,z,z-4*t,m,Q[j-1]]))
            assert slack>0
            inv.append(floor(slack*100000))
    print("Initial margins in grid units",inv)

def along(x,y,k,pp):
    n={'A':3,'Z':4,'B':8}[k]
    result=0
    for p in pp:
        vals=[p(*[(u*(n-j)+v*j)/n for u,v in zip(x,y)]) for j in range(n+1)]
        for key in vals[0]:
            for weight in mat(n):
                c=sum(a*v[key] for a,v in zip(weight,vals))
                assert c>0,(x,y,k,key,c)
                result+=1
    return result

def verify():
    assert __debug__
    initialize()
    data=json.loads((base/'segments6.json').read_text('utf8'))
    assert len(data)==len(rows)==len(nx)==len(prev)==16
    count=dict.fromkeys('AZB',0)
    coeffs=0
    for i,r in enumerate(rows):
        assert nx[i][0]+1==nx[i][1] and nx[i][0] in prev[nx[i][1]]
        for j in prev[i]:
            assert nx[j][1] in prev[nx[i][0]]
        assert r[0]>-1 and r[6]>-1 and r[2]+r[10]>0 and r[10]>-2 and r[14]+r[10]>0
        assert b(r[15],r[11])<3
        for j in range(16):
            if i in prev[j]:
                assert rows[j][16]<=b(r[14],r[10])<=b(r[15],r[11])<=rows[j][17]
        e,o=[rows[j] for j in nx[i]]
        for k,pp in [('A',[lambda y,u,q=q:checkA(y,u,r,e,q) for q in r[16:]]),
                     ('Z',[lambda z,t,m=m:checkZ(z,e,o,m) for m in r[14:16]]),
                     ('B',[lambda z,t,m=m:checkB(z,t,o,m) for m in r[14:16]])]:
            fs=faces(r,k)
            paths=data[i][k]
            assert len(paths)==(1 if k=='Z' else len(fs))
            for j,(_,_,raw) in enumerate(paths):
                v=[tuple(map(F,xy)) for xy in raw]
                x,y=v[0],v[-1]
                if k=='Z':
                    assert x[0]==r[10] and y[0]==r[11]
                else:
                    def gap(f,p):return f[0]*p[0]+f[1]*p[1]-f[2]
                    assert all(gap(fs[j],p)==0 for p in v)
                    for a,l in [(x,y),(y,x)]:
                        assert any(gap(f,a)<=0 and gap(f,a)<gap(f,l) for f in fs)
                for u,w in zip(v,v[1:]):
                    count[k]+=1
                    coeffs+=along(u,w,k,pp)
    print("Segment counts",count,"strictly positive coefficients tested",coeffs)

if __name__=='__main__':verify()
