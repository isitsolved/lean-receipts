"""Independently test 3-colorability by branching on triangular-lattice points."""
from itertools import combinations

def triangles(n):
    points = [(i,j) for i in range(n) for j in range(n-i)]
    index = {p:i for i,p in enumerate(points)}
    result = set()
    for (x,y),(u,v) in combinations(points,2):
        a,b = u-x,v-y
        for t in ((x-b,y+a+b),(x+a+b,y-a)):
            if t in index:
                result.add(tuple(sorted((index[x,y],index[u,v],index[t]))))
    return points, sorted(result)

def proper(n):
    points,ts = triangles(n)
    count = len(points)
    incidence = [[] for _ in points]
    for i,j,k in ts:
        incidence[i].append((j,k))
        incidence[j].append((i,k))
        incidence[k].append((i,j))
    def solve(colors,remaining):
        best = None
        for i in remaining:
            forbidden = {colors[j] for j,k in incidence[i] if colors[j]!=-1 and colors[j]==colors[k]}
            poss = {0,1,2}-forbidden
            if not poss:
                return None
            score = (len(poss),-sum(colors[j]!=-1 or colors[k]!=-1 for j,k in incidence[i]),i)
            if best is None or score<best[0]:
                best = score,i,poss
        if best is None:
            return list(colors)
        _,i,poss = best
        for color in sorted(poss):
            colors[i]=color
            witness=solve(colors,remaining-{i})
            if witness is not None:
                return witness
        colors[i]=-1
        return None
    init=[-1]*count; init[0]=0
    return len(ts),solve(init,set(range(1,count)))
if __name__=='__main__':
    for n in [8,9]:
        ntri,witness=proper(n)
        print(n,ntri,witness,flush=True)
        assert (witness is not None)==(n==8)
