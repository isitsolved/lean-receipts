"""Independent arithmetic verification using cumulative counts, no valuation loops."""
from Saving import *
def cap(f,c,u):
    return 0 if u==0 else 2**(f*(c-(c+u-1)//u))
def wt(d,u,C):return 2**(d*C) if u==C else 2**(d*u)-2**(d*(u+1))
def val(f,c,r):
    n=9+c*r*f
    H=max(c,8)
    def both(f,c,u,v):return cap(f,c,u)+cap(f,c,v)
    total=0
    for i in range((r if f==2 else 0)+1):
        a=sum(wt(1,u,H)*wt(1,v,H)*both(1,1,u,v)*both(1,8,u,v)*both(f,c,u,v)**(r-i)
              for u in range(H+1) for v in range(H+1))
        b=sum(wt(2,w,c)*(2*cap(f,c,w))**i for w in range(c+1))
        total+=a*b*comb(r,i)
    return F(total,2**(2*n))
if __name__=='__main__':
    for a,h in [(190,3),(222,4),(226,4)]:
        for t in (0,1):
            form=sorted([r['point'] for r in rows if r['a']==a],key=lambda r:-len(r))[t]
            f=1+t
            c={190:4,222:12,226:22}[a]
            r=(2 if a==226 else 4)//f
            assert [(s,min(e,h*e-d//s))for e,s,d in form]==[(1,1),(1,8)]+[(f,c)]*r
            v=val(f,c,r)
            assert v==saving(form,h)[0]
            print(a,f,c,r,v)
