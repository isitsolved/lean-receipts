"""Pure adjacent twists on labelled PGL2(8) conjugacy classes."""
from RealBraid import *
from collections import Counter
pts=list(range(9))
def line(v):
    x,y=v
    assert x or y
    return M[x][P[-P.index(y)]] if y else 8
def vec(j):return (j,1) if j!=8 else (1,0)
def perm(a):return tuple(line(mv(a,vec(j))) for j in pts)
def comp(f,g):return tuple(f[j] for j in g)
def inverse(f):return tuple(f.index(i) for i in pts)
def action(i,x,y):
    # alpha^i on x and 1 on y
    B=fromcols([vec(x),vec(y)])
    return perm(conj(B,(P[i],0,0,1)))
def endpoint(g,i):
    a=next(j for j in pts if mv(g,vec(j))==sc(P[i],vec(j)))
    b=next(j for j in pts if mv(g,vec(j))==vec(j))
    assert action(i,a,b)==perm(g)
    return (a,b)
def header():
    labels=[1,2,4,-4,-2,-1]
    pairs=sorted(it.permutations(pts,2),key=lambda p:(not(set(p)<={0,8} or next(i for i in p if i not in (0,8))==1),p!=(0,8),p))
    assert pairs[0]==(0,8)
    assert pairs[10]==(8,0) and all(set(pairs[k])!={0,8} for k in range(12) if k not in (0,10))
    print(pairs[:12])
    assert len(set(pairs[:12]))==12
    ident=tuple(pts)
    group=sorted({perm(x) for x in it.product(K,repeat=4) if det(x)})
    idx={g:i for i,g in enumerate(group)}
    pi={p:i for i,p in enumerate(pairs)}
    assert len(group)==504 and idx[ident]==0
    def map1(g,p):return pi[g[p[0]],g[p[1]]]
    normalize={(g[0],g[8],g[1]):idx[inverse(g)] for g in group}
    assert len(normalize)==504
    trans=[[map1(g,p) for p in pairs]for g in group]
    norm=[[normalize.get((x,y,z),0)for z in pts]for x,y in pairs]
    C=[[idx[action(i,x,y)] for x,y in pairs] for i in labels]
    prod=[[idx[comp(g,h)]for h in group] for g in group]
    inverse_id=[idx[inverse(g)]for g in group]
    # Number of labelled tuples before imposing generation or dividing by conjugation.
    a=Counter({0:1})
    for cls in C:
        b=Counter()
        for i,k in a.items():
            for j in cls:b[prod[i][j]]+=k
        a=b
    total=sum(n for i,n in a.items() if i and prod[i][i]==0)
    signs=sum(sum(i*j for i,j in zip(labels,s))%7==0 for s in it.product([-1,1],repeat=6))
    assert signs==10 and total==17415143424 and total-signs*9*8**5*7==504*34512896
    print('all tuples',total,'/504',total/504,'half',total/1008,flush=True)
    seed=[pi[endpoint(g,l)]for g,l in zip(G,labels)]
    assert len(set(C[0]))==72 and all(len(set(c))==72 for c in C)
    for k in range(6):
        for g in range(504):
            for q in range(72):
                assert C[k][trans[g][q]]==prod[prod[g][C[k][q]]][inverse_id[g]]
    twists=[]
    for i in range(5):
        d=[]
        for x in range(72):
            t=[]
            for y in range(72):
                j=prod[C[i][x]][C[i+1][y]]
                t.append(trans[j][x]*72+trans[j][y])
            d.append(t)
        twists.append(d)
    def code(a):
        if type(a)==int:return str(a)
        return '{'+','.join(map(code,a))+'}'
    table=[('ss','mul[504][504]',prod),('ss','rev[504]',inverse_id),('ss','gen[6][72]',C),('ss','tw[5][72][72]',twists),
        ('ss','nm[72][9]',norm),('bb','act[504][72]',trans),('bb','ab[72][2]',pairs),('bb','init[6]',seed)]
    with open('Nielsen.h','w')as f:
        for t,n,a in table:f.write('static const '+t+' '+n+'='+code(a)+';\n')
        f.write('#define TOTAL '+str(total)+'ULL\n')
if __name__=='__main__':header()
