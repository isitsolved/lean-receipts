"""Independently enumerate colour-class trades using one SAT instance per frozen template."""
from collections import deque
from itertools import combinations
from pathlib import Path
import json,sys,time
from pysat.solvers import Cadical195
N=78;rows=[tuple(range(i,i+4*d,d)) for i in range(N) for d in range(1,(77-i)//3+1)]
assert len(rows)==975

def canonical(word):
    names={};return ''.join('.' if s=='.' else str(names.setdefault(s,len(names))) for s in word)

def std(word):return min(canonical(word),canonical(word[::-1]))

def completions(template,k):
    flex=[i for i in range(N) if template[i]=='.'];used=sorted(set(template)-{'.'})
    free=[c for c in '0123456' if c not in used]
    assert len(free)==k  # Every reached state in this computation uses seven colours.
    def y(p):return p+1
    def x(i,c):return 79+i*k+c
    rules=[];holes=[y(i) for i in range(N)]
    # At most one missing position; zero holes is an accepted solution.
    # A running disjunction implements pairwise exclusion in linear size.
    top=79+N*k
    for j in range(N):
        rules.append([-holes[j],top+j])
        if j:rules.extend([[-(top+j-1),top+j],[-holes[j],-(top+j-1)]])
    before=[[] for _ in range(k)]
    for i in flex:
        colours=[x(i,c) for c in range(k)]
        opts=[y(i)]+colours;rules.append(opts);rules.extend([-a,-b] for a,b in combinations(opts,2))
        for c in range(1,k):rules.append([-colours[c]]+before[c-1])
        for c,t in enumerate(colours):before[c].append(t)
    for row in rows:
        possible_holes=[y(p) for p in row];vars=[i for i in row if template[i]=='.'];m=len({template[p] for p in row}-{'.'})
        if m>=3 or (m==2 and vars):continue
        if m+min(k,len(vars))<3:rules.append(possible_holes);continue
        if m==1:
            for c in range(k):rules.append(possible_holes+[-x(i,c) for i in vars])
        else:
            for a,b in combinations(range(k),2):rules.append(possible_holes+[x(i,c) for i in vars for c in range(k) if c not in (a,b)])
    with Cadical195(bootstrap_with=rules) as slv:
        while slv.solve():
            on={v for v in slv.get_model() if v>0}
            hole=next((i for i in range(N) if y(i) in on),None)
            w=list(template);blocking=[]
            if hole is not None:blocking.append(-y(hole))
            for i in flex:
                if i==hole:continue
                c=next(c for c in range(k) if x(i,c) in on);w[i]=free[c];blocking.append(-x(i,c))
            if hole is not None:w[hole]='.'
            w=''.join(w)
            assert all('.' in {w[p] for p in q} or len({w[p] for p in q})>=3 for q in rows)
            if hole is None:
                Path('../witness78.json').write_text(json.dumps(list(map(int,w)))+'\n');print('WITNESS',w,flush=True);raise SystemExit
            yield std(w)
            slv.add_clause(blocking)

def main():
    k=int(sys.argv[1]);seed=std(Path(sys.argv[2]).read_text().strip());out=Path(sys.argv[3])
    known={seed};queue=deque([seed]);templates=set();visits=results=0;t=time.monotonic()
    with out.open('w') as f:
        print(seed,file=f)
        while queue:
            w=queue.popleft()
            for group in combinations('0123456',k):
                key=std(''.join('.' if q in group else q for q in w))
                if key in templates:continue
                templates.add(key)
                for z in completions(key,k):
                    results+=1
                    if z not in known:known.add(z);queue.append(z);print(z,file=f)
            visits+=1
            if visits%50==0:f.flush();print(visits,len(known),len(templates),round(time.monotonic()-t,1),flush=True)
    print('complete',visits,len(known),len(templates),results,flush=True)
if __name__=='__main__':main()
