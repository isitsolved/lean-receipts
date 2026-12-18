"""Small independent certificates, standard library. Points numbered 0..14."""
assert __debug__
E=tuple(range(15))
def perm(*parts):
    f=list(E)
    for p in parts:
        for i,j in enumerate(p):f[j]=p[(i+1)%len(p)]
    assert sorted(f)==list(E)
    return tuple(f)
def comp(f,g):return tuple(f[x]for x in g)
def typ(f):
    S=set(E);parts=[]
    while S:
        x=min(S);n=0
        while x in S:S.remove(x);x=f[x];n+=1
        parts.append(n)
    return tuple(sorted(parts))
def primitive(h,g):
    # For every prospective partner of 0, merge pairs forced equivalent.
    # Require transitivity separately.
    T={0};L=[0]
    for i in L:
        for j in (h[i],g[i]):
            if j not in T:T.add(j);L.append(j)
    if len(T)!=15:return False
    for i in range(1,15):
        c=list(E);q=[(0,i)]
        for a,b in q:
            if c[a]!=c[b]:
                u,v=c[a],c[b];c=[u if k==v else k for k in c]
                q.extend([(h[a],h[b]),(g[a],g[b])])
        if len(set(c))>1:return False
    return True
G=perm(*[(i,i+1,i+2)for i in range(0,15,3)])
def rooted(fixed):
    # First triple 0,1,2, with h(0)=0. Introduce the remaining
    # triples one at a time by their first contact with a previous one.
    a=[0]+[-1]*14
    def visit(i,k,r):
        while i<k and a[i]>=0:i+=1
        if i==k:
            if k==15 and not r:yield tuple(a)
            return
        if r:
            a[i]=i
            yield from visit(i+1,k,r-1)
        for j in range(i+1,k):
            if a[j]<0:
                a[i]=j;a[j]=i
                yield from visit(i+1,k,r)
                a[j]=-1
        if k<15:
            a[i]=k;a[k]=i
            yield from visit(i+1,k+3,r)
            a[k]=-1
        a[i]=-1
    yield from visit(1,3,fixed-1)

def inverse(p):return tuple(p.index(i) for i in E)
def canonical(h,g=G):
    # With one fixed point, the rooted labelling is canonical.
    x=next(i for i in E if h[i]==i)
    labels=[x,g[x],g[g[x]]]
    for i in labels:
        a=h[i]
        if a not in labels:labels.extend([a,g[a],g[g[a]]])
    assert len(labels)==15
    p=tuple(labels);q=inverse(p)
    assert comp(q,comp(g,p))==G
    return comp(q,comp(h,p)),p
def transpositions(h):return [(i,h[i])for i in E if h[i]>i]
def check2():
    # Distinct fixed point 0, fixed G. Count labelled pairings of 1..14.
    h=[0]*15
    counts={}
    total=0
    def run(S):
        nonlocal total
        if S:
            i=S[0]
            for k,j in enumerate(S[1:],1):
                h[i]=j;h[j]=i
                run(S[1:k]+S[k+1:])
            return
        total+=1
        if typ(comp(h,G))!=(6,9):return
        a=[0,1,2]
        for i in a:
            j=h[i]
            if j not in a:a.extend([j,G[j],G[G[j]]])
        if len(a)==15:
            q=canonical(tuple(h))[0]
            counts[q]=counts.get(q,0)+1
    run(E[1:])
    print('all matchings',total,'connected survivors',sum(counts.values()))
    assert total==135135
    return counts
if __name__=='__main__':
    allh=list(rooted(1))
    L=[h for h in allh if typ(comp(h,G))==(6,9)]
    print(len(allh),len(L))
    assert len(set(allh))==len(allh)==60 and len(L)==2
    assert check2()=={h:1944 for h in L}
    for j,h in enumerate(L):
        assert canonical(h)[0]==h
        q,p=canonical(h,inverse(G))
        assert q==h and comp(p,p)==E
        assert comp(p,comp(h,p))==h and comp(p,comp(G,p))==inverse(G)
        assert primitive(h,G)
        z=E
        for a in [h,G,h,G,h,G,G]:z=comp(z,a)
        assert typ(z)==[(2,13),(1,1,2,11)][j]
        print('class',j,'h',transpositions(h),'p',transpositions(p),'word',typ(z))
