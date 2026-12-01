"""Independent checks of the exact interval result and the finite insertion obstruction."""
from itertools import combinations
from pathlib import Path
from collections import Counter

def progressions(n,length):
    return [tuple(range(a,a+d*length,d)) for d in range(1,(n-1)//(length-1)+1) for a in range(n-(length-1)*d)]

def mask(seq):
    return sum(1<<x for x in seq)

def restricted_growth(prefix,n):
    if len(prefix)==n:
        yield prefix; return
    for c in range(max(prefix,default=-1)+2):
        yield from restricted_growth(prefix+(c,),n)

def test_general():
    counts=Counter()
    for n in range(1,111):
        for length in range(2,min(n+3,18)):
            q,r=divmod(n,length); target=max(0,q-r,q+r+1-length)
            triples=progressions(n,length)
            blocked=[ap for ap in triples if ap[0]-(ap[1]-ap[0])<0 and ap[-1]+(ap[1]-ap[0])>=n]
            pivot={ap[r] for ap in blocked}; strip=set(range(r*(q+1),r*(q+1)+target)); assert strip==pivot
            classes=[[ap for ap in blocked if ap[1]-ap[0]==d] for d in (q,q+1)]
            family=max(classes,key=len); assert len(family)==target and len(set().union(*map(set,family)))==target*length
            counts['packing and cover']+=1
            if n<=14:
                edges=list(map(mask,blocked)); minimum=min(t.bit_count() for t in range(1<<n) if all(t&e for e in edges));assert minimum==target
                counts['exhaustive transversal']+=1
            if 3<=length<=n<=8:
                bigger=progressions(n,length+1); possible=set()
                for col in restricted_growth((),n):
                    if all(len({col[i] for i in p})>=3 for p in bigger):
                        possible.update(p for p in triples if len({col[i] for i in p})==1)
                    counts['colour partitions checked']+=1
                assert possible==set(blocked)
    return counts

def test_insertions():
    w=list(map(int,(Path(__file__).parent/'k7_N77.txt').read_text().split())); assert len(w)==77 and set(w)==set(range(7))
    assert all(len({w[i] for i in q})>=3 for q in progressions(77,4));qs=progressions(78,4);assert len(qs)==975
    cover={(2,27,52,77),(0,25,50,75),(13,30,47,64)}; assert cover<=set(qs)
    failed={}
    for p in range(78):
        for c in range(7):
            v=w[:p]+[c]+w[p:];B={q for q in qs if len({v[i] for i in q})<3};assert B&cover;failed[p,c]=B
    # The failures on three individual insertions are pairwise disjoint.
    three=[failed[t] for t in [(77,4),(0,5),(35,4)]];assert all(not x&y for x,y in combinations(three,2));return len(failed),len(qs)
if __name__=='__main__':
    print(dict(test_general()));print('insertions and progressions',test_insertions())
