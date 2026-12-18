"""Rectangular sieve on inner and Tate parameters. No abscissa bound."""
from Elliptic import family,pencil,inner
from Height import pairs
from math import gcd,isqrt
from collections import Counter
if not __debug__:raise SystemExit('enable assertions')
def red(x,p):return x.numerator*pow(x.denominator,-1,p)%p
def local(p,t):
    if t in (0,1,None):return None
    a,b,d=map(lambda x:red(x,p),family(t)[:3])
    if not d:return None
    out={-64*a**3*pow(d,-1,p)%p}
    for r in range(p):
        f=(r**3+a*r+b)%p
        if pow(f,(p-1)//2,p)==p-1:continue
        k=(3*r*r+a)%p;q=(12*r*f-k*k)%p;u=8*f*f%p
        I=(32*k**3-108*u+36*q*k)**2+81*(4*k*k*q*q+4*q**3-108*u*u+72*q*k*u)
        P=3*q*q-36*k*u+4*k*k*q
        den=-729*1728*f*f*d*P**3%p
        if den:
            out.add(I**3*pow(den,-1,p)%p)
        elif I%p:out.add(None)
        else:return None
    return out
def prime(p):return all(p%i for i in range(2,isqrt(p)+1))
def lens(u,v):
    h=u*v*(u-v)
    e=0
    while h%3==0:h//=3;e+=1
    if not e:return 0
    d=h*(u**3-8*u*u*v+5*u*v*v+v**3)%9
    return (8 | (1 if e%3==1 and d in (4,5) else 0)
          | (2 if e>=8 else 0)
          | (4 if e>=10 or (e%2 and e>=5) or (e%2==0 and d%3==1) else 0))
def blocks(p):
    vals=[pencil(inner(i,p),p) for i in [*range(p),None]]
    groups=[local(p,t if t<p else None)for t in range(p+1)]
    return [frozenset(t for t,g in enumerate(groups) if g is None or k in g) for k in vals]
def masks(data,T):
    full=(1<<len(T))-1
    row=[]
    for p,g in data.items():
        cell=[bytearray((len(T)+7)//8)for j in range(p+1)]
        inv=[pow(j,-1,p) if j else None for j in range(p)]
        for i,(u,v)in enumerate(T):
            z=inv[v%p]
            cell[p if z==None else u*z%p][i>>3]|=1<<(i%8)
        cell=[int.from_bytes(b,'little')for b in cell]
        vals={k:sum(cell[j]for j in k)for k in set(g)}
        a=[vals[k]for k in g]
        row.append((sum(x.bit_count()for x in a)/(p+1),p,a))
    row.sort()
    return full,[(p,g)for _,p,g in row]
def run(U,V,maxP):
    T=[(u,v,lens(u,v)) for u,v in pairs(V) if u*v*(u-v)%3==0]
    print('T',len(T),flush=True)
    data={p:blocks(p) for p in range(11,maxP+1) if prime(p)}
    ready={}
    for k in (0,1,2,3):
        part=[(u,v)for u,v,flags in T if flags&(1<<k)]
        print('disk',k,len(part),flush=True)
        ready[k]=masks(data,part)
    counts=Counter()
    for b in range(1,U+1):
        rows={k:(mask,[(p,pow(b,-1,p) if b%p else None,g)for p,g in mods])for k,(mask,mods)in ready.items()}
        for a in range(-U,U+1):
            if gcd(a,b)!=1 or (b==1 and abs(a)==1):continue
            if (a*(a*a-9*b*b))%11==0:counts[11]+=1;continue
            x=b*(b-a)*(b+a)
            k=0 if x%3 else 1 if x%9 else 2 if x%27 else 3
            bits,row=rows[k]
            counts[k]+=1
            for p,l,g in row:
                bits&=g[a*l%p if l!=None else p]
                if not bits: break
            if bits:
                pos=(bits&-bits).bit_length()-1
                raise AssertionError(((a,b),[(u,v)for u,v,flags in T if flags&(1<<k)][pos]))
        if b%500==0:print('completed',b,flush=True)
    print('inner',sum(counts.values()),sorted(counts.items()))
    print('PASS rectangular exclusion',U,V,maxP)
if __name__=='__main__':
    import sys
    run(*map(int,sys.argv[1:]))
