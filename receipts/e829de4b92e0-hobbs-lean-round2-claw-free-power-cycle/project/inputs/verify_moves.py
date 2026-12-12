"""Exact checks for topology transitions in G. Requires only Python 3.10+.
Every use of a graph isomorphism has an explicit edge permutation.
Computes all connected even edge sets by expansion along incident edges.
"""
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement
from functools import lru_cache
from math import prod
import json,sys

@lru_cache(None)
def circles(t):
    # A circuit is a nonempty connected 2-regular set of edges.
    incidences=[[] for _ in range(2*len(t)//3)]
    for k,(a,b) in enumerate(t):
        assert 0<=a<b<len(incidences)
        incidences[a].append(k);incidences[b].append(k)
    assert all(len(row)==3 for row in incidences)
    got=set()
    def path(start,u,seen,used):
        for e in incidences[u]:
            if e in used:continue
            a,b=t[e]; w=a+b-u
            if w==start:got.add(tuple(sorted(used|{e})))
            elif w not in seen:path(start,w,seen|{w},used|{e})
    for u in range(len(incidences)):path(u,u,{u},set())
    return sorted(got)

def iso(t,S,p,T,Q):
    assert len(t)==len(T) and sorted(p)==list(range(len(t)))
    def stars(t,p):
        n=len(t)*2//3
        return sorted(tuple(sorted(p[i] for i,e in enumerate(t) if j in e)) for j in range(n))
    assert stars(t,p)==stars(T,range(len(T)))
    assert sorted(sorted(p[j] for j in c) for c in S)==sorted(Q)

def structural(d,maps):
    templates=[]
    for state,*_ in d:
        if state not in templates:templates.append(state)
    assert len(templates)==len(maps)
    # At rank two any two of the three cycles can be the marked ones.
    starts=[s for s in templates if len(s[0])==3]
    assert len(starts)==2 and all(t==[[0,1]]*3 for t,S in starts)
    assert sorted(len(S) for t,S in starts)==[2,3]
    examined=set()
    for j,(t,S) in enumerate(templates):
        C=circles(tuple(map(tuple,t)))
        assert len(S)==len(set(map(tuple,S))) and set(map(tuple,S))<=set(C)
        assert [tuple(row[0]) for row in maps[j]]==list(combinations_with_replacement(range(len(t)),2))
        for source,p,target in maps[j]:
            assert 0<=target<len(d) and d[target][0]==[t,S]
            iso(t,S,p,t,S)
            assert sorted(p[i] for i in source)==d[target][1]
            examined.add(target)
    assert examined==set(range(len(d)))
    for (t,S),(i,j),T,P,old,new,outcomes in d:
        m=len(t); n=2*m//3
        assert 0<=i<=j<m
        # Check the subdivision of each old segment. An insertion cuts
        # the segment in two or three pieces in its stored direction.
        idx=0; pieces=[]
        for k,(a,b) in enumerate(t):
            q=[a]+([n] if i==k else [])+([n+1] if j==k else [])+[b]
            indices=[]
            for u,v in zip(q,q[1:]):
                assert T[idx]==sorted((u,v))
                indices.append(idx);idx+=1
            pieces.append(indices)
        assert idx==m+2 and len(T)==m+3 and T[-1]==[n,n+1]
        C=circles(tuple(map(tuple,T)))
        assert old==[list(c) for c in C if idx not in c]
        assert new==[list(c) for c in C if idx in c]
        def expand(c):return sorted(y for h in c for y in pieces[h])
        assert sorted(expand(c) for c in S)==sorted(P)
        assert sorted(expand(c) for c in circles(tuple(map(tuple,t))))==old
        for R,target,p in outcomes:
            assert target in templates
            assert sorted(c for c in R if idx not in c)==sorted(P)
            assert any(idx in c for c in R) and all(c in old+new for c in R)
            iso(T,R,p,*target)
    return templates

def model(entry):
    _,_,t,S,old,new,options=entry
    n=len(t)
    def line(ceiling,c,k,h=False):
        vec=[0]*(2*n+1)
        for i in c:
            vec[i]=1
            if h: vec[n+i]=1
        vec[-1]=-k
        return tuple(vec if ceiling else [-v for v in vec])
    def up(c,k):return line(True,c,k)
    def lo(c,k):return line(False,c,k)
    base=[]
    for i in range(n):
        base.append(lo([i],1))
        v=[0]*(2*n+1); v[i]=1;v[i+n]=-2;base.append(tuple(v))
    splits=[]
    for c in old:
        if c in S:base.extend([lo(c,17),up(c,20),line(True,c,31,True)])
        else:base.extend([lo(c,33),up(c,42)])
    for c in new:
        base.extend([lo(c,17),up(c,42)])
        splits.append([[up(c,20),line(True,c,31,True)],[lo(c,33)]])
    # The ear belongs to at least one new short cycle.
    splits.append([[up(c,20)] for c in new])
    # To escape each listed outcome, some new cycle must disagree with it.
    for R,_,_ in options:
        splits.append([[lo(c,33) if c in R else up(c,20)] for c in new])
    return base,splits

def certify(entry,proof):
    base,splits=model(entry)
    dim=2*len(entry[2])
    tally=Counter()
    def visit(node,active):
        tag=node[0];tally[tag]+=1
        if tag=='L':
            assert len(node)==2 and len(node[1])>0 and len(node[1])%2==0
            a=[0]*(dim+1)
            for i,w in zip(node[1][::2],node[1][1::2]):
                assert type(i)==type(w)==int and 0<=i<len(active) and 0<w
                for k,b in enumerate(active[i]):a[k]+=w*b
            assert a[-1]>0 and not any(a[:-1])
            return
        if tag=='I':
            _,k,b,left,right=node
            assert type(k)==type(b)==int and 0<=k<dim
            l=[0]*(dim+1);l[k]=1;l[-1]=-b
            r=[0]*(dim+1);r[k]=-1;r[-1]=b+1
            visit(left,active+[tuple(l)]); visit(right,active+[tuple(r)])
        else:
            assert tag=='D' and type(node[1])==int and 0<=node[1]<len(splits)
            for extra,child in zip(splits[node[1]],node[2:],strict=True):
                visit(child,active+extra)
    visit(proof,base)
    return tally
def inputs():
    read=lambda s:Path(s).read_text(encoding='utf8')
    d=json.loads(read('transitions-full.json'))
    maps=json.loads(read('maps.json'))
    p=[json.loads(line) for line in read('gproofs.jsonl').splitlines()]
    return d,maps,p
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    d,m,p=inputs()
    t=structural(d,m)
    print('templates',len(t),'by rank',sorted(Counter(len(shape)//3+1 for shape,S in t).items()))
    print('raw insertion positions',sum(map(len,m)),'representatives',len(d))
    counts=Counter()
    for a,b in zip(d,p,strict=True):counts+=certify(a,b)
    print('integer splits',counts['I'],'disjunction splits',counts['D'],'contradiction leaves',counts['L'])
    print('PASS: the stated ear operation cannot leave the supplied topology family.')
