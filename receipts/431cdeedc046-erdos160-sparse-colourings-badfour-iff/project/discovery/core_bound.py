"""Bound the number of rows in any obstruction to seven colours by explicit colourings."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import itertools,json,math,sys
from ortools.linear_solver import pywraplp
root=Path(__file__).resolve().parent
rows=[tuple(range(a,a+4*d,d)) for d in range(1,26) for a in range(78-3*d)]
index={q:i for i,q in enumerate(rows)}
reverse=[index[tuple(77-x for x in q[::-1])] for q in rows]
def faults(w):
 return tuple(i for i,(a,b,c,d) in enumerate(rows) if len({w[a],w[b],w[c],w[d]})<3)
def reverse_family(key):return tuple(sorted(reverse[i] for i in key))
def insert(pool,w,key):
 if not key:
  assert not faults(w);(root.parent/'witness78.json').write_text(json.dumps(list(map(int,w)))+'\n');raise SystemExit('SEVEN-COLOUR WITNESS')
 if key not in pool:pool[key]=w
 r=reverse_family(key)
 if r not in pool:pool[r]=w[::-1]
def seedpool():
 pool={}
 for name in ['faults.txt','pool.txt']:
  p=root/name
  if not p.exists():continue
  for l in p.read_text().splitlines():
   w,*vals=l.split();key=tuple(map(int,vals));insert(pool,w,key)
 return pool
class Bound:
 def __init__(self):
  self.s=pywraplp.Solver.CreateSolver('GLOP');self.x=[self.s.NumVar(0,self.s.infinity(),'') for _ in rows];self.obj=self.s.Objective();self.obj.SetMinimization()
  for x in self.x:self.obj.SetCoefficient(x,1)
  self.family={}
 def add(self,pool):
  for key in pool:
   if key in self.family:continue
   con=self.s.Constraint(1,self.s.infinity());self.family[key]=con
   for e in key:con.SetCoefficient(self.x[e],1)
 def optimise(self,pool):
  self.add(pool);assert self.s.Solve()==self.s.OPTIMAL
  # Round dual weights down to fixed-point, then recompute the normalization exactly.
  positive=[(pool[k],k,int(con.dual_value()*1000000+1.e-6)) for k,con in self.family.items() if con.dual_value()>1.e-8];loads=[0]*975
  for w,k,p in positive:
   for e in k:loads[e]+=p
  scale=max(loads);value=Fraction(sum(p for _,_,p in positive),scale);cert={'denominator':scale,'numerator':sum(p for _,_,p in positive),'lower_bound':math.ceil(value),'words':[[w,p] for w,k,p in positive if p>0]};(root/'fractional-certificate.json').write_text(json.dumps(cert)+'\n')
  # The obstacle is invariant under reflection, so averaging mirrored prices is legitimate.
  raw=[x.solution_value() for x in self.x];weights=[(v+raw[reverse[i]])/2 for i,v in enumerate(raw)];(root/'prices.txt').write_text(' '.join(str(v) for v in weights)+'\n');return float(value),len(positive),weights
if __name__=='__main__':
 p=seedpool();v,n,w=Bound().optimise(p);print('Initial lower bound',v,'certifying words',n,'positive prices',sum(v>1.e-8 for v in w))
