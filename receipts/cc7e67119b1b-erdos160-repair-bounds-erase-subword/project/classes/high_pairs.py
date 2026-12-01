from pathlib import Path
from itertools import combinations
from pysat.solvers import Cadical195
from next_class import model,rows
import json,time,sys
root=Path(__file__).parent
def active_words():
    recs=list(map(json.loads,(root/'maximal-partners.jsonl').read_text().splitlines()))
    return sorted({r['class'] for r in recs if r['threshold']==14 and r['status']=='SAT'})
def list_pairs():
 out=[]
 for a in active_words():
    rules,_=model(a,14)
    with Cadical195(bootstrap_with=rules) as slv:
        while slv.solve():
            on=set(slv.get_model());b=''.join('1' if i+1 in on else '0' for i in range(78));assert b.count('1')==14
            out.append((a,b));slv.add_clause([-(i+1) for i in range(78) if b[i]=='1'])
 (root/'high-pairs.json').write_text(json.dumps(out,indent=2)+'\n');print('exact 17+14 pairs up to reflection',len(out),flush=True)
def complete(a,b,total):
    k=total-2;label=lambda i:0 if a[i]=='1' else 1 if b[i]=='1' else None
    ids=[i for i in range(78) if label(i) is None];rules=[];prior=[[] for _ in range(k)]
    def x(i,c):return 1+i*k+c
    for i in ids:
        options=[x(i,c) for c in range(k)];rules.append(options);rules.extend([-p,-q] for p,q in combinations(options,2))
        for c in range(1,k):rules.append([-options[c]]+prior[c-1])
        for c,v in enumerate(options):prior[c].append(v)
    for row in rows:
        rem=[i for i in row if label(i) is None];fixed={label(i) for i in row}-{None}
        if len(fixed)>=2 and rem:continue
        if not rem:assert len(fixed)>=3;continue
        if len(fixed)==1:
            for c in range(k):rules.append([-x(i,c) for i in rem])
        else:
            for u,v in combinations(range(k),2):rules.append([x(i,c) for i in rem for c in range(k) if c not in (u,v)])
    return rules,x
def solve():
 out=root/'high-pair-completions.jsonl'
 for a,b in json.loads((root/'high-pairs.json').read_text()):
    for total in (7,8):
        rules,x=complete(a,b,total);t=time.monotonic()
        with Cadical195(bootstrap_with=rules) as slv:
            slv.conf_budget(300000);ans=slv.solve_limited();r=dict(first=a,second=b,palette=total,status={None:'unknown',True:'SAT',False:'UNSAT'}[ans],secs=round(time.monotonic()-t,3))
            if ans:
                pos=set(slv.get_model());w=[0 if a[i]=='1' else 1 if b[i]=='1' else 2+next(c for c in range(total-2) if x(i,c) in pos) for i in range(78)]
                assert all(len({w[p] for p in row})>=3 for row in rows);r['word']=w
                if total==7:(root.parent/'witness78.json').write_text(json.dumps(w)+'\n')
        with out.open('a') as f:print(json.dumps(r),file=f)
        if ans and total==7:return
if __name__=='__main__':list_pairs();solve()
