"""Decide whether an inserted copy of a given 77-word can be repaired within a Hamming budget."""
from itertools import combinations
from pathlib import Path
from pysat.card import CardEnc,EncType
from pysat.solvers import Cadical195
import json,time,sys
N=78;K=7
aps=[(i,i+d,i+2*d,i+3*d) for d in range(1,26) for i in range(78-3*d)]
root=Path(__file__).resolve().parent
seed=list(map(int,(root.parent/'k7_N77.txt').read_text().split()))

def x(i,c):return 1+i*K+c
def clauses(mode='pair'):
    rules=[];top=N*K
    for i in range(N):
        opts=[x(i,c) for c in range(K)];rules.append(opts);rules.extend([-a,-b] for a,b in combinations(opts,2))
    if mode=='pair':
        for a,b in combinations(range(K),2):
            gate=[]
            for i in range(N):
                top+=1;gate.append(top);rules.extend([[-x(i,a),top],[-x(i,b),top]])
            rules.extend([-gate[i] for i in q] for q in aps)
    elif mode=='eq':
        eq={}
        for i,j in combinations(range(N),2):
            top+=1;eq[i,j]=top
            for c in range(K):rules.append([-x(i,c),-x(j,c),top])
        for q in aps:rules.extend([-a,-b] for a,b in combinations([eq[p] for p in combinations(q,2)],2))
    else:raise ValueError(mode)
    return top,rules

def build(budget,mode):
    top,rules=clauses(mode)
    skip=[top+i+1 for i in range(N)];top+=N
    diff=[top+i+1 for i in range(N)];top+=N
    rules.append(skip);rules.extend([-a,-b] for a,b in combinations(skip,2))
    for h in range(N):
        for i in range(N):
            if i!=h:rules.append([-skip[h],x(i,seed[i-(i>h)]),diff[i]])
    card=CardEnc.atmost(lits=diff,bound=budget,encoding=EncType.seqcounter,top_id=top)
    return rules+card.clauses,skip

def run(budget,limit,mode,output):
    rules,skip=build(budget,mode)
    prior={}
    if output.exists():
        for r in map(json.loads,output.read_text().splitlines()):prior[r['hole']]=r['status']
    with Cadical195(bootstrap_with=rules) as slv:
        for h in sorted(range(N),key=lambda p:min(p,77-p)):
            if prior.get(h) in ['SAT','UNSAT']:continue
            t=time.monotonic();slv.conf_budget(limit);v=slv.solve_limited(assumptions=[skip[h]])
            r=dict(hole=h,budget=budget,limit=limit,status={None:'unknown',False:'UNSAT',True:'SAT'}[v],secs=round(time.monotonic()-t,4))
            if v:
                pos=set(slv.get_model());w=[next(c for c in range(K) if x(i,c) in pos) for i in range(N)]
                assert sum(w[i]!=seed[i-(i>h)] for i in range(N) if i!=h)<=budget
                assert all(len({w[i] for i in q})>=3 for q in aps)
                (root.parent/'witness78.json').write_text(json.dumps(w)+'\n');r['word']=w
            with output.open('a') as f:print(json.dumps(r),file=f)
            if v:return
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],Path(sys.argv[4]))
