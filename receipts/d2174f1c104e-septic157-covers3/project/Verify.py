"""Independent finite-field check of recorded prime witnesses using an irreducible
factor of Phi_7 rather than the cyclotomic etale algebra. Python 3 and NumPy.
"""
from pathlib import Path
import numpy as np
from itertools import product
from math import gcd
import json,sys
if not __debug__:raise SystemExit('enable assertions')
U=[1,2,4,3,6,7,5]
def mul(a,b):return U[(U.index(a)+U.index(b))%7] if a*b else 0
def root(f,x):
    s=0
    for c in f:s=mul(s,x)^c
    return s==0
class Model:
    def __init__(self,p):
        assert p>2 and all(p%d for d in range(2,p)) and p!=7
        self.p=p
        d=self.d=next(j for j in range(1,7)if (p**j-1)%7==0)
        if d==1:
            t=next(i for i in range(2,p)if (i**7-1)%p==0)
            coef=[t]
        elif d==2:
            t=next(i for i in range(p)if (i**3+i*i-2*i-1)%p==0)
            coef=[-1,t]
        elif d==3:
            t=next(i for i in range(p)if (i*i+i+2)%p==0)
            coef=[1,1+t,t]
        else:coef=[-1]*6
        F=np.eye(d,dtype=np.int64)
        T=np.roll(F,-1,axis=0)
        T[-1]=coef
        roots=[F[0]]
        for i in range(10):roots.append(roots[-1]@T%p)
        self.red=np.array(roots[:2*d-1])
        self.Z=np.array(roots[:7])
        assert np.all(roots[7]==roots[0]) and len(set(map(tuple,self.Z)))==7
        self.tensor=np.array([[roots[i+j] for j in range(d)]for i in range(d)])
        self.reps=[]
        seen=set()
        for i in range(1,7):
            if i in seen:continue
            self.reps.append(i)
            seen.update(i*p**j%7 for j in range(d))
    def times(self,a,b):
        if self.d==1:return (a*b)%self.p
        return ((a[...,None]*b[...,None,:]).reshape(*a.shape[:-1],-1)@self.tensor.reshape(self.d**2,self.d))%self.p
    def logs(self,x):
        e=(self.p**self.d-1)//7
        y=x
        for bit in bin(e)[3:]:
            y=self.times(y,y)
            if bit=='1':y=self.times(y,x)
        out=np.full(x.shape[:-1],-1,dtype=np.int64)
        for j,r in enumerate(self.Z):out[np.all(y==r,axis=-1)]=j
        assert np.all((out>=0)|np.all(x==0,axis=-1))
        return out
    def arrays(self,coeff,m):
        p=self.p
        zv=np.array([coeff@self.Z[[(i*j)%7 for j in range(1,6)]]%p for i in range(1,7)])
        for i in range(6):
            for j in range(i):assert not np.any(np.all(zv[i]==zv[j],axis=1))
        count=p**m
        grid=(np.arange(count)[:,None]//np.array([p**j for j in range(m)]))%p
        sums=np.zeros((len(coeff),2),dtype=np.int64)
        for start in range(0,count,24000):
            g=grid[start:start+24000]
            z=np.zeros((len(coeff),len(g)),dtype=np.int64)
            mask=np.ones(z.shape,dtype=bool)
            for i in self.reps:
                x=zv[i-1]
                vec=[np.broadcast_to(self.Z[0],x.shape),x]
                while len(vec)<=m:vec.append(self.times(x,vec[-1]))
                r=self.logs((g@np.stack(vec[:-1],axis=1)+vec[-1][:,None])%p)
                mask&=r>=0
                z+=pow(i,-1,7)*r
            for j,b in enumerate((1,-1)):
                sums[:,j]^=np.bitwise_xor.reduce(np.array(U)[b*z%7]*mask,axis=1)
        return sums