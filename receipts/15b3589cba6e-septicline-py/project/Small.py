"""Two exact good Frobenius calculations. Python 3, no imports beyond itertools."""
from itertools import product
if not __debug__:
    raise RuntimeError("Enable assertions")

def branch_norms():
    def norm(f):
        z=[1]+[0]*6
        for i in range(1,7):
            w=f(i)
            a=[sum(z[j]*w[(k-j)%7]for j in range(7))for k in range(7)]
            z=[b-a[6]for b in a]
        assert not any(z[1:])
        return z[0]
    def x(i): return [int(j==3*i%7)+int(j==5*i%7)for j in range(7)]
    n=[norm(lambda i:[a-b for a,b in zip(x(i),x(i*k))])for k in range(2,7)]
    m=norm(lambda i:[int(j==5*i%7)-int(j==3*i%7)for j in range(7)])
    assert n==[7,56,7,56,7] and m==7
    print("Norms",n,m)
branch_norms()

def check(p):
    d=next(i for i in range(1,7) if pow(p,i,7)==1)
    def red(v):
        return tuple((w-v[-1])%p for w in v)
    def add(a,b):
        return tuple((x+y)%p for x,y in zip(a,b))
    def mul(a,b):
        z=[0]*7
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                z[(i+j)%7]+=x*y
        return red(z)
    def power(a,m):
        b=one
        while m:
            if m&1:b=mul(b,a)
            a=mul(a,a)
            m//=2
        return b
    z=[red([int(i==j) for j in range(7)]) for i in range(7)]
    one=z[0];zero=tuple(0 for _ in range(7))
    A=[];U=[]
    for i in range(1,7):
        k=pow(i,-1,7)
        a,b=z[5*k%7],z[3*k%7]
        A.append(add(a,b))
        U.append(add(a,tuple(-v for v in b)))
    for i in range(6):
        for j in range(i):
            assert power(add(A[i],tuple(-v for v in A[j])),p**d-1)==one
    pw=[1,2,4,3,6,7,5]  # 1,t,...,t^6 in F_2[t]/(t^3+t+1)
    v=one
    for i,u in enumerate(U,1):v=mul(v,power(u,i))
    y=z.index(power(v,(p**d-1)//7))*pow(d,-1,7)%7
    s=r=1;rows=[]
    for m in (1,2,3):
        s=pw[(pw.index(s)+y)%7] if s else 0
        r=pw[(pw.index(r)-y)%7] if r else 0
        for coeff in product(range(p),repeat=m):
            w=one
            for i,(a,u) in enumerate(zip(A,U),1):
                g=one
                for c in coeff:
                    g=add(mul(a,g),(c,0,0,0,0,0,0))
                w=mul(w,power(mul(g,power(u,m)),i))
            if w==zero:continue
            t=power(w,(p**d-1)//7)
            k=z.index(t)*pow(d,-1,7)%7
            s^=pw[k];r^=pw[-k]
        rows.append((s,r))
    assert all(v in [0,1]for row in rows for v in row)
    assert rows[0][0]==rows[2][1] and rows[0][1]==rows[2][0]
    assert rows[1][0]==rows[1][1]
    return [1,*[row[0]for row in rows],1]

for p,expected in [(3,[1,0,1,1,1]),(13,[1,1,0,1,1])]:
    poly=check(p)
    assert poly==expected
    print(p,poly)
