"""Produce circuit witnesses for each finite transition, without trusting
the generator's decisions about validity or coverage."""
from MakeTests import base,cases,structural
from verify_moves import circles
import json,sys
d,m,p=cases()
templates=structural(d,m)
def l(x):
    return json.dumps(x,separators=(',',':'))
def walk(t,I):
    here=t[I[0]][0]
    J=[];vs=[];todo=set(I)
    while todo:
        choices=sorted(i for i in todo if here in t[i])
        assert choices
        i=choices[0]
        todo.remove(i)
        J.append(i);vs.append(here)
        here=sum(t[i])-here
    assert here==vs[0] and len(vs)==len(set(vs))
    return f'({l(J)},{l(vs)})'
def print_rows(t):
    return '['+','.join(f'({u},{v},0)' for u,v in t)+']'
def witnesses(t,C):
    return '['+','.join(walk(t,I) for I in C)+']'
header='''namespace Hobbs.MiddleGraph
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option Elab.async false
'''
tail='\nend Hobbs.MiddleGraph\n'
def patterns():
    code='import Hobbs.R2.TAdvance\n'+header
    for i,(t,S) in enumerate(templates):
        C=circles(tuple(map(tuple,t)))
        code+=f"""
def d{i:02d} : Pattern := ⟨{print_rows(t)}, {l(C)}, {l(S)}⟩
def c{i:02d} : List (Band × Band) := {witnesses(t,C)}
theorem cert{i:02d} : verified d{i:02d}.rows d{i:02d}.family c{i:02d} = true := by decide +kernel
"""
    (base/'TPatterns.lean').write_text(code+tail,encoding='utf8')
def build():
    patterns()
    for b in range(10):
        lines=(base/f'TBatch{b:02d}.lean').read_text('utf8')
        code=f'import Hobbs.R2.TBatch{b:02d}\nimport Hobbs.R2.TPatterns\n'+header
        for j,w in enumerate(d):
            if f'def plan{j:03d} ' not in lines:continue
            g,(i,k),t,S,old,new,out=w
            a=templates.index(g)
            n=len(g[0])*2//3
            code+=f"""
def q{j:03d} : List (Band × Band) := {witnesses(t,old+new)}
theorem shape{j:03d} : Checks d{a:02d} {n} {i} {k} plan{j:03d} :=
  inspect_sound (p := c{a:02d}) (q := q{j:03d}) (by decide +kernel)
"""
        (base/f'TVerify{b:02d}.lean').write_text(code+tail,encoding='utf8')
if __name__=='__main__':build()
