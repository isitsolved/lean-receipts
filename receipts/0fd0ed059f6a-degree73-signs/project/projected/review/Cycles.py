"""Independent finite-field cycle check conditional on the supplied Hecke pairs."""
from collections import Counter
import json
from hashlib import sha256
from pathlib import Path
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parents[1]
d=json.loads((base/'eigen.json').read_bytes())
data=json.loads((base/'types.json').read_bytes())
def m(a,b):
    v=0
    for i in range(3):
        if b&(1<<i):v^=a<<i
    if v&16:v^=22
    if v&8:v^=11
    return v
def norm(a,b,c):
    t=next(i for i in range(1,8)if m(i,a or b or c)==1)
    return m(t,a),m(t,b),m(t,c)
points={(1,i,j) for i in range(8)for j in range(8)}|{(0,1,j)for j in range(8)}|{(0,0,1)}
def cycle(f):
    perm={p:norm(*f(*p))for p in points}
    assert set(perm.values())==points
    c=Counter()
    while perm:
        p=next(iter(perm));q=perm.pop(p);n=1
        while q!=p:q=perm.pop(q);n+=1
        c[str(n)]+=1
    return tuple(sorted(c.items()))
def types(a,b):
    # The companion handles the cyclic case. A repeated root must be rational.
    c={cycle(lambda x,y,z:(z,x^m(b,z),y^m(a,z)))}
    for r in range(1,8):
        if m(r,r)==b and m(r,m(r,r))^m(a,m(r,r))^m(b,r)==1:
            s=a
            c.add(cycle(lambda x,y,z:(m(r,x),m(r,y),m(s,z))))
            if r==s:c.add(cycle(lambda x,y,z:(x^y,y,z)))
    return c
assert set(data)==set(d)
for p,row in data.items():
    expected={tuple(sorted(u.items())) for u in row}
    assert expected==types(*d[p]),(p,d[p],expected,types(*d[p]))
print('Verified all',len(data),'prime cycle lists from the Hecke pairs.')
# At 157 a transvection has nine fixed points. Other points are paired by (x,y) -> (x+1,y).
for u in range(8):
    for r in range(2,8):
        # Count on the nine points with y=0 and on transvection pairs with y=1.
        assert {m(r,i) for i in range(1,8)}==set(range(1,8))
        a=1;seen=set()
        while a not in seen:seen.add(a);a=m(a,r)
        assert len(seen)==7 # the two other points are fixed
        Q={(min(x,x^1),z)for x in range(8)for z in range(8)}
        C=Counter()
        while Q:
            a,b=Q.pop();x,z=a,b;n=0
            while True:
                x=min(x^u,x^u^1);z=m(r,z);n+=1
                if (x,z)==(a,b):break
                Q.remove((x,z))
            C[n]+=1
        assert C==({1:4,7:4}if u in (0,1)else {2:2,14:2})
print('Verified all 48 transvection/Frobenius actions at 157.')
