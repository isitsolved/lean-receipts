import sys
from itertools import permutations, combinations
from liao import encode, decode, decorate, undecorate, put
from orbits import codes

def des(w, cyclic=False):
    return tuple(i+1 for i in range(len(w) if cyclic else len(w)-1)
                 if w[i] > w[(i+1)%len(w)])

def rot(w):
    return w[-1:]+w[:-1]

def test(n):
    codeset = set(codes(n))
    count = 0
    for p in permutations(range(n)):
        w, f = encode(p)
        assert decode(w,f) == p
        assert (w,sum(f)) in codeset
        assert all(1 <= a < w.count(i) for i,a in enumerate(f,1))
        assert w.count(0) == sum(i==x for i,x in enumerate(p))
        b = tuple(x-n if x>i else x for i,x in enumerate(p))
        assert sum(f)==sum(x<0 for x in b)
        assert des(w)==des(b) and sum(des(w))==sum(des(p))-sum(f)
        assert encode(tuple((x+1)%n for x in rot(p)))==(rot(w),f)
    for k in range(n+1):
        for s in combinations(range(n),k):
            for q in permutations(range(k)):
                u = put(n,s,q)
                p = tuple(x if i in s else None for i,x in enumerate(u))
                w,f = decorate(p)
                assert undecorate(w,f)==p
                b = tuple(-1 if x is None else x-n-1 if x>i else x for i,x in enumerate(p))
                assert des(tuple(n if x is None else x for x in w)) == des(b)
                assert sum(f)==sum(x < -1 for x in b)
                assert sum(des(b))==sum(des(tuple(-1 if x is None else x for x in p)))-sum(f)
                count += 1
    print(n, count, 'OK',flush=True)

for i in range(int(sys.argv[1])+1 if len(sys.argv)>1 else 8):
    test(i)

