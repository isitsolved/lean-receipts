from direct import *
import random
rng=random.Random(631)
count=0
for p in (2,3,5,7,11,13,17,19,23,29,31):
    for P in [p,p*p,p**3,p**6]:
        for b in (1,p+1):
            d=P*b
            for i in range(120):
                v=[rng.randrange(d) for _ in range(p)]
                if i%2: v=[(u*b+i)%d for u in v]
                if i%4==0: v=[(u*p*b+i)%d for u in v]
                if i%8==0: v=[(u*p**2*b+i)%d for u in v]
                q=sum(v)
                a=(v[0] if len(set(v))==1 else q//p) % d
                if len(set(v))>1 and q%p==0:
                    a=(q//p+rng.randrange(p)*(d//p))%d
                w=bridge(v,p,d,q,a)
                assert (sum(w)-1)%d==0
                x=bridge(turn(w,rng.randrange(p)),p,d,q,a,True)
                assert least(v)==least(x),(p,d,q,v,w,x)
                count+=1
print("bridge tests",count,flush=True)
for n in (18,25,27,32,49,64,81,97,121,125,225,243,256,343,512,729):
    for j in range(12):
        B=tuple(i for i in range(n) if rng.randrange(2))
        A=forward(n,B)
        assert len(A)==len(B) and (sum(B)-triangle(len(A)))%(n//period(A,n))==0
        assert B==inverse(n,spin(A,rng.randrange(n),n),sum(B)%n)
    print("sampled",n,flush=True)

