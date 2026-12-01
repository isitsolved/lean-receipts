from pathlib import Path
from itertools import combinations
from pysat.card import CardEnc,EncType
from pysat.solvers import Cadical195
import json,time,sys
from class_census_proof import rows,triples
root=Path(__file__).parent
def model(word,t):
 fixed={i for i,v in enumerate(word) if v=='1'}
 rules=[[-(i+1) for i in triple] for triple in triples]
 rules.extend([-(i+1)] for i in fixed)
 for row in rows:
  free=[i for i in row if i not in fixed]
  if len(free)==2:rules.append([-(i+1) for i in free])
 card=CardEnc.atleast(list(range(1,79)),t,top_id=78,encoding=EncType.totalizer);rules.extend(card.clauses);return rules,card.nv
def main():
 out=root/'maximal-partners.jsonl';done={}
 if out.exists():done={(r['class'],r['threshold']):r['status'] for r in map(json.loads,out.read_text().splitlines())}
 for word in sorted({min(w,w[::-1]) for w in (root/'size17.txt').read_text().split()}):
  for t in (16,15,14,13,12):
   prior=done.get((word,t))
   if prior=='SAT':break
   if prior=='UNSAT':continue
   rules,_=model(word,t);start=time.monotonic()
   with Cadical195(bootstrap_with=rules) as slv:
    slv.conf_budget(2000000);v=slv.solve_limited();r=dict(threshold=t,status={True:'SAT',False:'UNSAT',None:'unknown'}[v],secs=round(time.monotonic()-start,3));r['class']=word
    if v:
     pos=set(slv.get_model());r['partner']=''.join('1' if i+1 in pos else '0' for i in range(78));assert r['partner'].count('1')>=t
     assert all(not(a==b=='1') for a,b in zip(word,r['partner']))
     assert all(sum(r['partner'][i]=='1' for i in row)<=2 and not all(word[i]=='1' or r['partner'][i]=='1' for i in row) for row in rows)
   with out.open('a') as f:print(json.dumps(r),file=f)
   if v:break
if __name__=='__main__':main()
