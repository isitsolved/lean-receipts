"""Filter rational Tate parameters by necessary conditions before point search."""
from math import gcd
if not __debug__: raise RuntimeError("Enable assertions")

def allowed(H):
    good=[True]*(2*H+1)
    prime=[True]*(2*H+1)
    for p in range(2,2*H+1):
        if not prime[p]: continue
        for n in range(2*p,2*H+1,p):prime[n]=False
        if p==7 or (p>=5 and p%7 not in (1,6) and p%9 not in (1,8)):
            for n in range(p,2*H+1,p):
                if n%(p*p):good[n]=False
    good[0]=False
    return good

def pairs(H,unit5=False):
    good=allowed(H)
    # 5 divides exactly one of u,v,u-v; when u is not divisible by 5,
    # only v = 0 or u (mod modulus) is possible.
    modulus=125 if unit5 else 25
    for u in range(-H,H+1):
        if not good[abs(u)]: continue
        if u%5==0:
            if u%modulus: continue
            choices=[range(1,H+1)]
        else:
            choices=[range(modulus,H+1,modulus),range(u%modulus,H+1,modulus)]
        for vs in choices:
            for v in vs:
                if not(good[v] and good[abs(u-v)] and gcd(u,v)==1):continue
                if u*v*(u-v)*(u-5*v)%7: continue
                yield u,v
def brute(u,v,modulus=25):
    if not u or u==v or gcd(u,v)!=1:return False
    if u*v*(u-v)%modulus or u*v*(u-v)*(u-5*v)%7:return False
    n=abs(u*v*(u-v))
    p=2
    while p*p<=n:
        if n%p==0:
            if (p==7 or (p>=5 and p%7 not in (1,6) and p%9 not in (1,8))) and n%(p*p):return False
            while n%p==0:n//=p
        p+=1
    return n<5 or (n!=7 and (n%7 in (1,6) or n%9 in (1,8)))
if __name__=='__main__':
    for more in (False,True):
        assert set(pairs(120,more))=={(u,v) for u in range(-120,121) for v in range(1,121) if brute(u,v,125 if more else 25)}
        L=sorted((max(abs(u),v),u,v)for u,v in pairs(2000,more))
        print('unit5',more,'survivors by height',[(b,sum(h<=b for h,u,v in L)) for b in (25,50,100,200,500,1000,2000)])
        print(L[:12])
