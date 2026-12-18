"""Audit displayed finite-field witnesses without the original arithmetic code.

Python 3.10+ standard library. The inputs are published Hecke scalars.
The script does not recompute the spaces or the isolation of the lines.
"""
from math import gcd


def field(f):
    r = f.bit_length()-1
    n = 1 << r

    def mul(x,y):
        z = 0
        while y:
            if y&1:
                z ^= x
            x *= 2
            if x >= n:
                x ^= f
            y //= 2
        return z

    w = [1]
    while True:
        t = mul(w[-1],2)
        if t in w:
            break
        w.append(t)
    # This proves the binary quotient is a field, since each nonzero class is a power.
    assert t == 1 and len(w) == n-1
    return mul, w


def audit(level,f,rows,isolator):
    mul,w = field(f)
    n = len(w)+1
    unitary = level in (223,397)
    if unitary:
        q = 8 if level == 223 else 32
        assert n == q*q
        g = 3 if level==223 else 5
        logs = {pow(g,i,level):i for i in range(level-1)}
        assert len(logs)==level-1
    for p,A,B,C,root_logs,order,projective in rows:
        if unitary:
            assert C == (-logs[p]*(n-1)//3)%(n-1)
            assert B == (C+q*A)%(n-1)
            a,b,c = w[A], w[B], w[C]
        else:
            a,b,c = A,B,C
            assert c==1
        if p==isolator[0]:
            assert (a^b if isolator[1]=='sum' else a) == isolator[2]
        assert mul(a,b)!=c
        roots = [i for i,y in enumerate(w) if mul(mul(y^a,y)^b,y)==c]
        if root_logs is not None:
            assert roots==root_logs
        # Work in the quotient by Y^3+aY^2+bY+c, testing all smaller powers.
        x,y,z = 1,0,0
        first = None
        for i in range(1,order+1):
            x,y,z = mul(c,z),x^mul(b,z),y^mul(a,z)
            if y==z==0:
                if first is None:
                    first=i
                if x==1:
                    break
        assert i==order and (x,y,z)==(1,0,0) and first==projective
        # If sigma is the integral sign matching the auxiliary level, then
        # eps(sigma)=1. Raw adjugates would contribute eps(p)^(-j).
        for j in (1,2,3):
            s = 1 if p**j%4==1 else -1
            assert s**3*p**j%4==1 and gcd(p,2*level)==1
            if unitary:
                assert logs[s%level]%3==0
        print(level,n,p,(a,b,c),roots,order,first)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    # Each row gives p, a,b,c, logs of roots in F, linear order and projective order.
    # Scalars a,b,c are binary in the natural-weight rows, logs in the cubic rows.
    audit(157,11,[(3,0,2,1,[],73,73),(7,5,0,1,None,63,63)],(3,'sum',2))
    audit(659,59,[(3,30,28,1,None,1023,1023),(5,4,2,1,None,1023,1023),
                  (11,1,18,1,[],1057,1057)],(3,'sum',2))
    audit(739,19,[(3,8,6,1,[],273,91),(11,2,7,1,None,255,85)],(11,'one',2))
    audit(223,97,[(3,1,50,42,[],171,19),(5,33,33,21,[32,56,59],63,21),
                  (19,53,25,42,[8,35,62],63,7)],(3,'one',2))
    audit(397,1033,[(3,699,203,341,[169,465,730],1023,1023),
                    (13,271,829,341,[],2979,993)],(3,'one',field(1033)[1][699]))
