"""Independent 6x6 matrix check for the three braid actions and the certificates."""
from Ell import *
from Orbits import sl,mono

def squarefree(w):
    # Cancel adjacent inverse braid letters.
    out=[]
    for j in w:
        if out and out[-1]==-j:out.pop()
        else:out.append(j)
    return out

def expand(l):
    return squarefree(sum((small(i-1) if i>0 else rev(small(-i-1)) for i in l),[]))

def main():
    g=trySL();m=tryM()
    assert prod(g)==ident(2) and prod(m,3)==ident(3)
    assert generate(g,2)==504 and generate(m,3)==294
    print('g',g,'m',m)
    G=list(map(tensor,g,m))
    assert prod(G,6)==ident(6)
    assert [order(x,6)for x in G]==[2,2,2,3,2]
    rep,c=parabolic(G)
    print('A B C',rep)
    L=[[2,1,2,-1,-2,-1],[2,2,4,-2,-4],[3,1,2,-1,-3]]
    X,Y,Z=[box(G,rep,c,expand(l)) for l in L]
    for l,a in zip(L,[X,Y,Z]):print(l,expand(l),a)
    assert X==(3,2,7,4,3,7,0,7,5)
    assert Y==(0,2,3,1,4,0,4,5,2)
    assert Z==(1,4,3,0,7,7,0,3,7)
    assert [order(h,3)for h in [X,Y,Z]]==[9,7,2]
    Q=mm(X,Y,3);T=(5,3,6,3,3,6,6,5,0)
    U=(4,6,2,6,2,7,3,3,6);B=(2,6,0,0,7,5,1,5,4)
    assert mm(Q,T,3)==ident(3) and mm(B,U,3)==ident(3)
    for i,a in zip([1,5,6],[Z,prod([Q,Z,T],3),prod([T,Z,Q],3)]):
        b=list(ident(3));b[i]=4
        assert prod([B,a,U],3)==tuple(b)
    print('Three elementary matrices with coefficient 4, product coefficient 5.')
    sl();mono()
    print('OK')
if __name__=='__main__':main()
