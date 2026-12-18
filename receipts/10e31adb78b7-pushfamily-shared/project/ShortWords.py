from RealBraid import *
from collections import deque
def ternary():
    reps,c=parabolic(G)
    a=[loop(G,reps,c,*w)[0]for w in data]
    def s(A):
        m=add(A,E)
        u=next(x for x in columns(m,3)if any(x))
        i=next(i for i,x in enumerate(u) if x)
        v=sc(P[-P.index(u[i])],m[i*3:i*3+3])
        assert tuple(M[x][y]for x in u for y in v)==m
        return u,v
    seed=s(a[0])
    def pair(b,c):return dot(b[1],c[0])
    db={b:([i],t) for i,t in enumerate(a)for b in (s(t),)}
    track={t:b for b,(w,t)in db.items()}
    new=list(db)
    for count in range(9):
        for x in new:
            for i,t in enumerate(a):
                A=mm(mm(t,db[x][1]),t)
                if A not in track:
                    b=s(A);db[b]=([i]+db[x][0]+[i],A)
                    track[A]=b
        y=[b for b in db if pair(seed,b) and not pair(b,seed)]
        z=[b for b in db if pair(b,seed) and not pair(seed,b)]
        for b in y:
            for c in z:
                if pair(b,c) and not pair(c,b):
                    m=M[pair(seed,b)][M[pair(b,c)][pair(c,seed)]]
                    if m!=1:
                        print('coefficient',m)
                        for v in [seed,b,c]:
                            print(db[v][0],v,db[v][1])
                        return
        new=list(db)
    raise AssertionError
def binary():
    seen={I:[]};q=[I]
    for v in q:
        for i,g in enumerate(G):
            w=mult(v,g)
            if w not in seen:seen[w]=seen[v]+[i];q.append(w)
    for t in [(1,1,0,1),(1,0,1,1),(2,0,0,5)]:
        print(t,seen[t])
if __name__=='__main__':ternary();binary()
