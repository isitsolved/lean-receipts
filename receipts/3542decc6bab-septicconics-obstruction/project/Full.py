"""Full geometric projective group using elations about one center."""
from Braid import *
def sub(A,B):return [[a^b for a,b in zip(u,v)] for u,v in zip(A,B)]
def vec(A,x):return [dot(r,x)for r in A]
def scale(v,x):return [m(x,t)for t in v]
def project(y):return scale(y,inv(next(x for x in y if x)))
def echelon(M):
    D={}
    for v in M:
        for i,u in sorted(D.items()):
            v=[a^b for a,b in zip(v,scale(u,v[i]))]
        if any(v):D[next(i for i,t in enumerate(v) if t)]=project(v)
    return len(D)
def column(N):return project(next(c for c in zip(*N) if any(c)))
def main(z):
    G=gens(0,z);assert G==gens(1,z)
    w,A=find(G)
    R=G[0]
    assert echelon(sub(R,I))==1 and power(R,7)==I
    u=column(sub(R,I));j=u.index(1)
    lam=vec(R,u)[j]
    assert lam not in (0,1)
    print("character",z,"centre",u,"eigenvalue",lam)
    rows=[]
    for i,T in enumerate(G):
        k=next(k for k in range(585)if project(vec(power(A,k),vec(T,u)))==u)
        H=times(power(A,k),T)
        # A^585 scalar, all T have order 2 or 7
        B=times(power(T,13),power(A,585-k))
        v=times(B,H)
        assert scalar(v)
        B=[scale(r,inv(v[0][0]))for r in B]
        assert times(H,B)==I
        D=sub(times(times(times(H,R),B),power(R,6)),I)
        if echelon(rows+[D[j]])==len(rows):continue
        assert echelon(D)==1 and column(D)==u and dot(D[j],u)==0
        print("i",i,"k",k,"form",D[j])
        rows.append(D[j])
        if len(rows)==3:break
    assert len(rows)==3 and echelon(rows)==3
if __name__=='__main__':main(1);main(-1)
