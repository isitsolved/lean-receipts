"""Test the path/cycle correspondence on every labelled graph up to six vertices."""
from collections import Counter
from functools import lru_cache
from itertools import combinations


def adjacency(edges, n):
    out = [set() for _ in range(n)]
    for x,y in edges:
        out[x].add(y)
        out[y].add(x)
    return out


def path_lengths(adj, s, t):
    lengths = set()
    def visit(v, used, size):
        if v == t:
            lengths.add(size)
            return
        for w in adj[v]-used:
            visit(w, used|{w}, size+1)
    visit(s, {s}, 0)
    return lengths


@lru_cache(maxsize=16384)
def cycle_lengths(edges, n):
    adj = adjacency(edges,n)
    out = set()
    for s in range(n):
        def visit(v, used):
            if len(used)>=3 and s in adj[v]:
                out.add(len(used))
            for w in adj[v]-used:
                if w>s:
                    visit(w,used|{w})
        visit(s,{s})
    return out


def check(edges, n, s, t, common_allowed):
    adj = adjacency(edges,n)
    assert t not in adj[s]
    paths = path_lengths(adj,s,t)
    original = cycle_lengths(edges,n)
    added = cycle_lengths(edges|{tuple(sorted((s,t)))},n)
    assert added == original | {p+1 for p in paths}
    common = adj[s]&adj[t]
    if common and (not common_allowed or len(common)>1 or min(len(adj[x]) for x in common)<4):
        return False
    merged = frozenset(tuple(sorted((s if x==t else x,s if y==t else y))) for x,y in edges)
    merged_adj = adjacency(merged,n)
    assert len(merged_adj[s])>=3 and all(len(merged_adj[v])>=3 for v in range(n)
                                         if v not in (s,t) and adj[v])
    old_sides = frozenset.union(frozenset(cycle_lengths(frozenset(e for e in edges if s not in e),n)),
                                frozenset(cycle_lengths(frozenset(e for e in edges if t not in e),n)))
    assert cycle_lengths(merged,n) == old_sides | {p for p in paths if p>=3}
    return True


counts=Counter()
for n in range(3,7):
    options=list(combinations(range(n),2))
    for mask in range(1<<len(options)):
        if mask.bit_count()*2<3*n-2:continue
        edges=frozenset(e for i,e in enumerate(options) if mask>>i&1)
        adj=adjacency(edges,n)
        if len(adj[0])!=2 or len(adj[1])!=2 or any(len(adj[i])<3 for i in range(2,n)):continue
        if 1 not in adj[0] and not adj[0]&adj[1]:
            assert check(edges,n,0,1,False)
            counts['nonadjacent']+=1
        if 1 in adj[0]:
            x,=adj[0]-{1};y,=adj[1]-{0}
            if x==y or y in adj[x]:continue
            rest=frozenset(e for e in edges if 0 not in e and 1 not in e)
            yes=check(rest,n,x,y,True)
            counts['adjacent, edge completion']+=1
            counts['adjacent, identification']+=int(yes)
print(dict(counts))

# Subdividing a Petersen edge twice exercises the adjacent-terminal case
# above the exhaustive range. Adding one extra vertex also tests duplication
# of a shared neighbour of degree four.
petersen=set()
for i in range(5):
    for x,y in [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]:
        petersen.add(tuple(sorted((x,y))))
petersen.remove((0,1))
for optional in (False,True):
    graph=set(petersen)
    if optional:
        graph.update((i,10) for i in [0,1,2,3])
    assert check(frozenset(graph),11 if optional else 10,0,1,True)
print('Two Petersen-based adjacent-terminal identifications verified.')
