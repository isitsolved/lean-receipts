"""Exact integer data and certificates, standard Python 3.10 or later."""
from verify import polynomial, D, maxima, ROWS, matrix_value
from math import gcd
from functools import reduce
import json
from pathlib import Path
def trim(a):
    while a and not a[-1]: a.pop()
    return a
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:c[i+j]+=x*y
    return trim(c)
def expand(p,d):
    return trim([a for x in p for a in [x]+[0]*(d-1)])
def div(a,b):
    assert b and b[0]==1
    q=[]
    for i,x in enumerate(a):
        q.append(x-sum(q[i-j]*b[j] for j in range(1,min(i+1,len(b))) if b[j]))
    assert mul(trim(q),b)==a
    return q
def gcdz(a,b):
    while b:
        r=a[:]
        while r and len(r)>=len(b):
            k=len(r)-len(b)
            c,h=r[-1],b[-1]
            r=[x*h for x in r]
            for i,x in enumerate(b):r[k+i]-=x*c
            trim(r)
            if r:
                g=reduce(gcd,r)
                r=[x//g for x in r]
        a,b=b,r
    return [x//a[0] for x in a]
def gcdmod(a,b,p):
    a=trim([x%p for x in a]); b=trim([x%p for x in b])
    while b:
        inv=pow(b[-1],-1,p)
        while a and len(a)>=len(b):
            k=len(a)-len(b)
            c=a[-1]*inv%p
            for i,x in enumerate(b):
                if x:a[k+i]=(a[k+i]-x*c)%p
            trim(a)
        a,b=b,a
    return a
def numerator(s,q,n):
    t=mul(s,q)[:len(s)]
    assert not any(t[n:]),(len(s),len(q),n)
    return trim(t[:n])

Q0={'Narayana':[1,-1,0,-1],'Fibonacci':[1,-1,-1],'Padovan':[1,0,-1,-1],
    'A271485':[1,0,-2,0,-1,0,1],'A271487':expand([1,-2,-2,-1],3),
    'A271488':expand([1,-4,0,0,15,0,-15,0,0,4,-1],4),'A271489':expand([1,-2,-1,-1],3)}
def add(a,b):
    c=a[:] if len(a)>len(b) else b[:]
    for i in range(min(len(a),len(b))): c[i]=a[i]+b[i]
    return trim(c)
def mod(a):
    return trim([x%17 for x in a])
def moddiv(a,b):
    a=mod(a); b=mod(b)
    q=[0]*max(0,len(a)-len(b)+1)
    inv=pow(b[-1],-1,17)
    while a and len(a)>=len(b):
        k=len(a)-len(b)
        c=a[-1]*inv%17
        q[k]=c
        for i,x in enumerate(b):
            if x:a[k+i]=(a[k+i]-x*c)%17
        trim(a)
    return trim(q),a
def bezout(P,Q):
    # A P + B Q = 1 + 17 C over the integers
    a,b,u,v=mod(P),mod(Q),[1],[]
    while b:
        t,r=moddiv(a,b)
        a,b,u,v=b,r,v,mod(add(u,mul([-x for x in t],v)))
    assert len(a)==1
    A=mod([x*pow(a[0],-1,17) for x in u])
    B,r=moddiv(add([1],mul(A,[-x for x in mod(P)])),Q)
    assert not r
    z=add(add(mul(A,P),mul(B,Q)),[-1])
    C=[x//17 for x in z]
    assert z==[17*x for x in C]
    mass=lambda l:sum(map(abs,l))
    assert mass(A)*mass(P)+mass(B)*mass(Q)+1+17*mass(C)<2**128
    return A,B,C
def build():
    raw=maxima((13,23),99)+[matrix_value(i) for i in range(100,1600)]
    phases=[]
    q=[1]
    for r,d in enumerate(D):
        h=expand(polynomial(d)[::-1],d)
        count=len(h)-1+(37-r)//14
        s=raw[r::14]
        n=numerator(s,h,count)
        g=gcdz(h,n)
        a,b=div(n,g),div(h,g)
        q=mul(q,div(b,gcdz(q,b)))
        phases.append(dict(r=r,d=d,H=h,N=n,initial=s[:count],g=g,den=b,num=a))
    Q=expand(q,14)
    P=numerator(raw,Q,len(Q)-1+24)
    assert len(P)==1032 and len(Q)==1009 and P[-1]==50
    for v in phases:
        v['T']=trim(P[v['r']::14])
        assert mul(v['T'],v['H'])==mul(q,v['N'])
    data={}
    for name in ROWS:
        if name=='A271486':
            a,b=P,Q
        else:
            b=Q0[name]
            s=maxima(ROWS[name][0],100)
            a=numerator(s,b,56)
        A,B,C=bezout(a,b)
        assert b[0]==1 and abs(b[-1])==1
        data[name]=dict(P=a,Q=b,A=A,B=B,C=C,order=len(b)-1,first=max(len(a),len(b)-1))
    return data,phases
if __name__=='__main__':
    data,phases=build()
    for name,v in data.items():print(name, v['order'], v['first'],v['P'][-1])
    Path('coefficients.json').write_text(json.dumps(dict(families=data,phases=phases),indent=1)+'\n',encoding='utf-8',newline='\n')

