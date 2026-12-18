from Ell import *
def actions(els,n):
    idx={g:i for i,g in enumerate(els)}
    tab=[[idx[mm(x,y,n)] for y in els] for x in els]
    one=idx[ident(n)]
    inv=[row.index(one) for row in tab]
    conj=[[tab[tab[x][y]][inv[x]] for y in range(len(els))]for x in range(len(els))]
    def act(m,w):
        m=list(m)
        for t in w:
            x,y=m[abs(t)-1:abs(t)+1]
            m[abs(t)-1:abs(t)+1]=(conj[x][y],x) if t>0 else (y,conj[inv[y]][x])
        return tuple(m)
    return idx,tab,one,inv,conj,act
def orbits(states,norm,act,words):
    states=set(states)
    out=[]
    while states:
        x=min(states);states.remove(x)
        seen=[x];out.append(seen)
        for t in seen:
            for w in words:
                q=norm(act(t,w))
                if q in states:states.remove(q);seen.append(q)
                else: assert q in seen
    return out
def sl():
    els=[s for s in product(range(8),repeat=4) if (M[s[0]][s[3]]^M[s[1]][s[2]])==1]
    idx,t,e,inv,conj,act=actions(els,2)
    a=idx[(1,1,0,1)]
    fix=[row for row in conj if row[a]==a]
    reps={k:next(row for row in conj if row[k]==a) for k in set(row[a] for row in conj)}
    def norm(w):
        p=reps[w[0]]
        return min(tuple(g[p[x]]for x in w)for g in fix)
    states=set()
    for b,c in product(reps,repeat=2):
        d=inv[t[t[a][b]][c]]
        if d!=e and t[t[d][d]][d]==e:
            states.add(norm((a,b,c,d)))
    start=norm(tuple(idx[g] for g in trySL()[:4]))
    for w in ([[1],[2]],[[1,1],[2,2],[2,1,1,-2]]):
        out=orbits(states,norm,act,w)
        print('SL2',len(states),[(len(q),start in q) for q in out])
        assert len(states)==54 and len(out)==1 and start in states
    return [[tuple(els[x] for x in w)+(ident(2),) for w in S]for S in out]
def mono():
    els=[tuple(P[l[i]] if j==p[i] else 0 for i in range(3) for j in range(3)) for p in permutations(range(3)) for a,b in product(range(7),repeat=2) for l in [(a,b,(-a-b)%7)]]
    idx,t,e,inv,conj,act=actions(els,3)
    all2=[u for u in range(len(els)) if u!=e and t[u][u]==e]
    all3=[u for u in range(len(els)) if u!=e and t[u][t[u][u]]==e]
    a=all2[0]
    fix=[row for row in conj if row[a]==a]
    reps={k:next(row for row in conj if row[k]==a) for k in all2}
    def norm(w):
        p=reps[w[0]]
        return min(tuple(g[p[x]]for x in w)for g in fix)
    states=set()
    for b,c,d in product(all2,all2,all3):
        q=inv[t[t[a][b]][t[c][d]]]
        if q in reps:
            states.add(norm((a,b,c,d,q)))
    start=norm(tuple(idx[g] for g in tryM()))
    out=orbits(states,norm,act,[small(i) for i in range(4)])
    print('mono',len(states),[(len(S),start in S,generate([els[x] for x in S[0]],3)) for S in out])
    assert sorted((len(S),start in S,generate([els[x] for x in S[0]],3)) for S in out)==[(9,False,6),(432,True,294)]
    S=next(S for S in out if start in S)
    from collections import Counter
    degree=len(S);total=0
    for i in range(4):
        unseen=set(S);cycles=Counter()
        while unseen:
            x=min(unseen);y=x;d=0
            while y in unseen:
                unseen.remove(y);y=norm(act(y,small(i)));d+=1
            assert y==x
            cycles[d]+=1
        total+=degree-sum(cycles.values())
        print('branch',i,dict(sorted(cycles.items())))
        assert cycles==({1:18,3:96,7:18} if i<3 else {2:48,14:24})
    print('degree',degree,'ramification',total,'genus',1+total//2-degree)
    assert degree==432 and total==1260
    def unmark(u):
        return min(norm(tuple(idx[tuple(P[(P.index(y)*a)%7] if y else 0 for y in els[x])] for x in u)) for a in range(1,7))
    marks={u:unmark(u) for u in S}
    smallset=set(marks.values());total=0
    for i in range(4):
        unseen=set(smallset);cycles=Counter()
        assert all(marks[norm(act(u,small(i)))]==marks[norm(act(marks[u],small(i)))] for u in S)
        while unseen:
            x=min(unseen);y=x;d=0
            while y in unseen:
                unseen.remove(y);y=marks[norm(act(y,small(i)))];d+=1
            assert y==x
            cycles[d]+=1
        total+=len(smallset)-sum(cycles.values())
        print('unmarked branch',i,dict(sorted(cycles.items())))
        assert cycles==({1:3,3:16,7:3} if i<3 else {1:8,2:4,14:4})
    print('unmarked degree',len(smallset),'ramification',total,'genus',1+total//2-len(smallset))
    assert len(smallset)==72 and total==206
    return [[tuple(els[x] for x in w)for w in S]for S in out]
if __name__=='__main__':sl();mono()
