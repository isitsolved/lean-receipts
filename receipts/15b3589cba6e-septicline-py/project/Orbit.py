"""Even divisor test over a splitting field. Polynomial coefficients low first."""
from math import prod
from fractions import Fraction
from random import Random

class Ring:
    def __init__(self,p=0):
        self.p=p
    def sc(self,x):
        return x%self.p if self.p else x
    def inv(self,x):
        return pow(x,-1,self.p) if self.p else Fraction(1)/x
    def trim(self,f):
        g=[self.sc(x) for x in f]
        while g and not g[-1]:g.pop()
        return g
    def add(self,a,b):
        if len(a)<len(b):a,b=b,a
        return self.trim([a[i]+s for i,s in enumerate(b)]+a[len(b):])
    def scale(self,a,k):return self.trim([x*k for x in a])
    def mul(self,*args):
        f=[1]
        for a in args:
            if not a:return []
            g=[0]*(len(a)+len(f)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(f):
                    g[i+j]+=x*y
            f=self.trim(g)
        return f
    def div(self,a,b):
        if not b:raise ZeroDivisionError
        c=self.inv(b[-1])
        q=[0]*max(0,len(a)-len(b)+1)
        while len(a)>=len(b):
            j=len(a)-len(b)
            q[j]=self.sc(c*a[-1])
            a=self.add(a,[0]*j+self.scale(b,-q[j]))
        return q,a
    def exact(self,a,b):
        q,r=self.div(a,b)
        assert not r
        return q
    def coprime(self,a,b):
        while b:a,b=b,self.div(a,b)[1]
        return len(a)==1
    def monicRoot(self,f):
        if not f or len(f)%2!=1:return None
        f=self.scale(f,self.inv(f[-1]))
        n=len(f)//2
        g=[0]*n+[1]
        for i in reversed(range(n)):
            g[i]=self.sc((f[i+n]-sum(g[j]*g[n+i-j] for j in range(i+1,n)))*self.inv(2))
        return g if self.mul(g,g)==f else None
    def rank(self,cols):
        basis={}
        for a in cols:
            while a:
                i=len(a)-1
                if i not in basis:
                    basis[i]=self.scale(a,self.inv(a[-1]))
                    break
                a=self.add(a,self.scale(basis[i],-a[-1]))
        return len(basis)

class Cover(Ring):
    labels=(1,2,3,-1,-2,-3)
    def __init__(self,p,points,units):
        super().__init__(p)
        assert not (p and p<=7) and len(points)==len(units)==6
        assert len(set(map(self.sc,points)))==6 and all(map(self.sc,units))
        self.L=[[self.sc(-x),1] for x in points]
        self.branch=self.mul(*self.L)
        self.table={}
        for i in range(7):
            for j in range(7):
                self.table[i,j]=self.mul(*(self.scale(l,u) for k,l,u in zip(self.labels,self.L,units)
                    if i*k%7+j*k%7>=7))
    def times(self,a,b):
        out=[[]for _ in range(7)]
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                k=(i+j)%7
                out[k]=self.add(out[k],self.mul(x,y,self.table[i,j]))
        return out
    def adj(self,f):
        # B_0=1, c_j= -Tr(f B_{j-1})/j, B_j=f B_{j-1}+c_j.
        b=[[1]]+[[]]*6
        for j in range(1,7):
            b=self.times(f,b)
            b[0]=self.scale(b[0],1-7*self.inv(j))
        n=self.times(f,b)
        assert not any(n[1:])
        return b,n[0]
    def test(self,f):
        assert len(f)==7 and len(f[0])<=9 and all(len(x)<=6 for x in f[1:])
        b,n=self.adj(f)
        if len(n)!=57:return 'infinity',None
        s=self.monicRoot(n)
        if not s:return 'norm',None
        der=self.trim([j*s[j] for j in range(1,len(s))])
        for a,reason in [(der,'multiple'),(self.branch,'branch'),(b[0],'corank')]:
            if not self.coprime(s,a):return reason,None
        cols=[]
        for i in range(7):
            j=(-i)%7
            t=self.mul(b[j],self.table[i,j])
            for k in range(2 if i else 5):
                cols.append(self.div([0]*k+t,s)[1])
        rank=self.rank(cols)
        assert rank in (16,17)
        return ('nonzero' if rank==17 else 'trivial'),s

def control():
    # z^7=17 A/B. Our integral basis has w1=z*B_rad.
    # Choose the units to put the factor 17 at a1.
    C=Cover(29,[0,1,2,3,27,18],[17,1,1,1,1,1])
    rng=Random(731)
    def rand(n):return C.trim([rng.randrange(29) for _ in range(n+1)])
    B,D,E=C.L[3:]
    U=C.mul(B,E)
    F=C.mul(U,D)
    f0=[C.scale(F,-1),[1]]+[[]]*5 # D times U(z-1)
    def candidate():
        h=[C.mul(rand(2),D,U)]
        for a in [E,E,[1],U,B,U]:
            h.append(C.mul(rand(2-(len(a)-1)),a))
        den=C.mul(D,U,U)
        return [C.exact(q,den) for q in C.times(C.times(h,h),f0)]
    for target in ['trivial','nonzero']:
        for _ in range(40):
            if target=='trivial':
                h=[rand(4)]+[rand(1)for _ in range(6)]
                f=C.times(h,h)
            else:f=candidate()
            status,s=C.test(f)
            if status==target:break
            assert status not in ('trivial','nonzero'),(target,status)
        else: raise AssertionError((target,status))
        print(target,f,s)
        f[0][0]=(f[0][0]+1)%29
        assert C.test(f)[0]=='norm'
    print('PASS: both ranks and perturbed controls')

if __name__=='__main__':
    if not __debug__:raise SystemExit('enable assertions')
    control()
