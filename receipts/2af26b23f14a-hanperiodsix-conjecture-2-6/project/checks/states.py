"""Independent finite check. U,V denote P,Q respectively. Shift indices run from -1 to 5."""
from collections import Counter
from functools import cache



@cache
def g(i):
    if i<0:return 0
    if not i:return 1
    if i%2:return -2*g(i//2)
    return g(i//2)-g(i//2-1)
# T is exponent of y, label indicates a monomial in U,V
all_mons=['U','V','UU','UV','VV']; k_range=range(-1,6)
def basis():
    for l in all_mons:
        for d in k_range: yield (l,d)
def pi(f,bit):
    def repl(a):
        return [('U',0),('V',0)] if 'UV'[bit]==a else [(a,2),(a,3)]
    def mul(x,y):return [(''.join(sorted(u+v)),i+j) for u,i in x for v,j in y]
    t=[('',f[1])]
    for a in f[0]:t=mul(t,repl(a))
    r=Counter()
    for l,d in t:
        k,odd=divmod(d,2)
        if odd:r[l,k]-=2
        else:r[l,k]+=1;r[l,k-1]-=1
    return dict(r)

tabs=[{z:pi(z,bit) for z in basis()} for bit in [0,1]]
def step(s,bit):
    return {z:sum(s[b]*v for b,v in r.items())%8 for z,r in tabs[bit].items()}

def emit(s):
    def D(l,d,n):
        if n==0:return s[l,d]
        return D(l,d+1,n-1)-D(l,d,n-1)
    # Q = (U+V)(z²), and z²U(z²) respectively
    a0=D('UU',0,2)+2*D('UV',0,2)+D('VV',0,2)
    a1=D('UU',2,2)
    c=D('UU',2,3)
    U=D('U',1,1)
    u=-2*U;v=D('U',1,2);w=-2*D('U',2,1)
    assert (a0-2)%4==(a1-4*U)%8==(v-2*U-2)%4==c%8==(U-D('U',2,1))%2==0
    assert u%2==v%2==w%2==0
    # A^{-1}=-[[4,3],[3,-2]]/17
    diag1=(-a1 + 2*u*u +3*u*v-v*v)%8
    off1=(c+4*u*v+3*(u*w+v*v)-2*v*w)%8 # twice the off-diagonal
    assert (a0%4,diag1,off1)==(2,4,4)
    assert ((-a1-3*u*v-v*v)%8, (c-4*u*v+3*(u*w+v*v)+2*v*w)%8)==(4,4)
    return a0%4,a1%8,c%8,u%4,v%4,w%4,diag1,off1

def bfs():
    start={q:(0 if 'V' in q[0] else g(q[1])%8) for q in basis()}
    assert step(start,0)==start
    st=[start]; tables=[]; d={tuple(start.values()):0}
    outs=Counter()
    for s in st:
        outs[emit(s)]+=1
        r=[]
        for bit in range(2):
            t=step(s,bit);k=tuple(t.values())
            if k not in d:
                d[k]=len(st);st.append(t)
            r.append(d[k])
        tables.append(r)
    print('35-coordinate full states',len(st),outs)
    return st,tables

def add(f,h):return f+h
def comp(f):return Counter({2*i:c for i,c in f.items()})
def mul(f,h):
    y=Counter()
    for i,c in f.items():
        for j,d in h.items():
            y[i+j]+=c*d
    return y
@cache
def R(k):
    if k==0:return Counter({0:1}),Counter()
    u,v=map(comp,R(k//2));r=add(u,v)
    return (mul(Counter({2:1,3:1}),u),r) if k%2 else (r,mul(Counter({2:1,3:1}),v))
def verify(st,t):
    for k in range(70):
        ix=0
        for b in bin(k)[2:]:ix=t[ix][int(b)]
        u,v=R(k)
        fs={'U':u,'V':v,'UV':mul(u,v),'UU':mul(u,u),'VV':mul(v,v)}
        for l,d in basis():assert st[ix][l,d]==sum(c*g(i+d) for i,c in fs[l].items())%8
    print('direct comparison of both polynomials and moments up to n=69 passed')

if __name__=="__main__":
    states, edges=bfs()
    assert len(states)==257
    verify(states,edges)
