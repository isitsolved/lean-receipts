from direct import *
import itertools
assert forward(6,(1,3,5))==(0,1,3)
assert forward(9,(3,7,8))==(0,1,3)
assert forward(9,(0,3,6))==(0,1,2)
assert forward(9,(1,2,6))==(0,3,6)
def val(x):
    return (x & -x).bit_length()-1 if x else 1000
i=j=0
for n in range(1,13):
    got=set()
    for w in itertools.product((0,1),repeat=n):
        k=w.count(0)
        B=tuple(t for t,x in enumerate(w) if not x)
        r=sum(B)%n
        z=inv_to_flex(w)
        assert flex_to_inv(z)==w
        assert z not in got
        got.add(z)
        orbit=sorted(set(turn(z,t) for t in range(n)))
        h=n//len(orbit)
        inv=sum(x>y for a,x in enumerate(w) for y in w[a+1:])
        assert inv%n==h*orbit.index(z)
        i+=1
        if n>=2 and r==1:
            assert unplus(n,*lplus(n,B))==B
            j+=1
        if n%2 or k%2 or val(n)<val(k) or val(k)>=val(r)+2 or (k==n and 2*r%n!=0):
            assert r%h==0
print("flex",i,"Lplus",j)

