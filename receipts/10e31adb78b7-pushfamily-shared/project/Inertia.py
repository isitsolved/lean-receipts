"""Independent GL2(F8) computation of the moving-involution returns."""
from collections import Counter
from itertools import product, combinations

K = range(8)
P = [1,2,4,3,6,7,5]
M = [[0 if not x*y else P[(P.index(x)+P.index(y)) % 7] for y in K] for x in K]
I = (1,0,0,1)
Z = (0,0)

def mm(X,Y):
    a,b,c,d = X
    e,f,g,h = Y
    return (M[a][e]^M[b][g],M[a][f]^M[b][h],
            M[c][e]^M[d][g],M[c][f]^M[d][h])

def mv(X,v):
    a,b,c,d = X
    s,t = v
    return M[a][s]^M[b][t],M[c][s]^M[d][t]

def add(v,w):
    return v[0]^w[0],v[1]^w[1]

def det(X):
    a,b,c,d = X
    return M[a][d]^M[b][c]

def inv(X):
    a,b,c,d = X
    r = M[P[-P.index(det(X))]]
    return r[d],r[b],r[c],r[a]

def im(X):
    a,b,c,d = X
    return (a^1,c) if a != 1 or c else (b,d^1)

def scalar(X):
    a,b,c,d = X
    return a == d and b == c == 0

def order(X):
    A = X
    for j in range(1,10):
        if scalar(A):
            return j,A
        A = mm(A,X)
    raise AssertionError

def exact_return(x,y):
    # Twist to the projective order on generators of the local column space.
    Q = mm(x,y)
    j,S = order(Q)
    for u,v in [(im(x),Z),(Z,im(y))]:
        z = add(u,mv(x,v))
        w = Z
        for _ in range(j):
            w = add(z,mv(Q,w))
        assert add(mv(S,u),add(w,mv(x,w))) == u
        assert add(mv(S,v),add(w,mv(y,w))) == v
    return j

def points(ratio):
    # Normalize the first nonzero homogeneous coordinate to one.
    def act(p):
        x,y,z = p
        w = (M[ratio][x],y,z)
        r = M[P[-P.index(next(a for a in w if a))]]
        return tuple(r[a] for a in w)
    pool = {(1,y,z) for y,z in product(K,repeat=2)}
    pool |= {(0,1,z) for z in K} | {(0,0,1)}
    lengths = Counter()
    while pool:
        x = pool.pop()
        y = act(x)
        n = 1
        while y != x:
            pool.remove(y)
            y = act(y)
            n += 1
        lengths[n] += 1
    return lengths

C = [[] for _ in range(7)]
for X in product(K,repeat=4):
    if X != I and det(X) and (1^X[0]^X[3]) == det(X):
        C[P.index(det(X))].append(X)
assert list(map(len,C)) == [63]+[72]*6
bad = 9*7*8**5*sum(sum(a*b for a,b in enumerate(s,1))%7 == 0
                    for s in product([-1,1], repeat=6))
assert bad == 20643840

def fixed(i,rest):
    # Quotient the ordered diagonal assignments by exchanging axes.
    ans = Counter()
    for m in (1,2):
        for A in combinations(rest,m):
            H = [(P[j],0,0,1) if j in A else (1,0,0,P[j]) for j in rest]
            Q = I
            for h in H:
                Q = mm(Q,h)
            candidates = [y for y in C[0] if mm(inv(Q),y) in C[i] and y[1]*y[2]]
            if not candidates:
                continue
            assert len(candidates) == 7
            # The two coordinate relations independently eliminate one
            # variable apiece. The return is Q on each remaining column.
            r = M[Q[0]][P[-P.index(Q[3])]] if m == 2 else 1
            assert points(r) == ({1:73} if r == 1 else {1:10,7:9})
            ans[P.index(r)] += 1
    assert ans == Counter(i*j%7 for j in [0,0,0,2,3,3,4,5,5])
    return ans

for i in range(1,7):
    rest = [j for j in range(1,7) if i != j]
    coeff = Counter({I:1})
    for j in rest:
        new = Counter()
        for X,n in coeff.items():
            for Y in C[j]:
                new[mm(X,Y)] += n
        coeff = new
    raw = Counter()
    for x,y in product(C[i],C[0]):
        j = exact_return(x,y)
        raw[j] += coeff[inv(mm(x,y))]
    assert sum(raw.values()) == 17415143424
    types = fixed(i,rest)
    raw[1] = sum(types.values())*504
    raw[7] -= bad+raw[1]
    assert all(n%(504*j)==0 for j,n in raw.items())
    cycles = {j:n//(504*j) for j,n in raw.items()}
    assert cycles == {1:9,2:1918976,3:1279395,7:2188885,9:1279395}
    print('label',i,'periods',dict(sorted(cycles.items())),
          'ratio exponents',dict(sorted(types.items())))
d = sum(j*n for j,n in cycles.items())
idx = d-sum(cycles.values())
h = 1-d+3*idx
h73 = 1-73*d+3*(73*idx+6*54)
assert (d,idx,h,h73) == (34512896,27846236,49025813,3578885249)
print('degree, index, genus, genus73',d,idx,h,h73)
