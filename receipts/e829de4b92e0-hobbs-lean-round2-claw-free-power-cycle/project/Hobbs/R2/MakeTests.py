"""Generate proof witnesses for Part G. Constraint construction is in TPlan.lean."""
from pathlib import Path
import sys, json
base = Path(__file__).resolve().parent
source = base.parents[1] / 'inputs'
if not source.exists():
    source = base.parents[3] / 'outputs' / 'hobbs-checked' / 'checks'
sys.path.insert(0, str(source))
from verify_moves import model, certify, structural

def cases():
    d = json.loads((source/'transitions-full.json').read_text('utf8'))
    m = json.loads((source/'maps.json').read_text('utf8'))
    p = [json.loads(a) for a in (source/'gproofs.jsonl').read_text('utf8').splitlines()]
    return d,m,p

def witness(z, tree):
    base,choices = model(z)
    def emit(node, active, k):
        if node[0] == 'L':
            vals = [f'({active.index(i)},{v})' for i,v in zip(node[1][::2],node[1][1::2],strict=True)]
            return '(.endAt [' + ','.join(vals) + '])'
        if node[0] == 'I':
            _,i,d,p,q = node
            assert d >= 0
            s = f'(.cut {i} {d})'
            alts = ((1,p),(1,q))
        else:
            assert node[0]=='D'
            s = f'(.choice {node[1]})'
            alts = tuple((len(v),e) for v,e in zip(choices[node[1]],node[2:],strict=True))
        children = [emit(c,list(range(k,k+l))+active,k+l) for l,c in alts]
        rev = '(.endAt [])'
        while children:
            rev = f'(.fork {s} {children.pop()} {rev})'
        return rev
    proof=emit(tree,list(range(len(base))),len(base))
    return proof

header='''import Hobbs.R2.TPlan
namespace Hobbs.MiddleGraph
open Hobbs.Expressions
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option Elab.async false
'''
def plan(z):
    _,_,t,S,old,new,out=z
    txt=lambda x: json.dumps(x,separators=(',',':'))
    return '⟨'+','.join(txt(x) for x in [len(t),old,S,new,[u[0] for u in out]])+'⟩'

def emit(key,z,node):
    p=plan(z)
    w=witness(z,node)
    return f'''
def plan{key} : Plan := {p}
def steps{key} : Proof Nat := {w}
theorem checked{key} : ¬ plan{key}.test.Feasible :=
  Test.impossible plan{key}.test steps{key} (by decide +kernel)
'''

if __name__=='__main__':
    d,m,p=cases()
    templates=structural(d,m)
    chunks=[]; body=''; count=0
    for i,(z,node) in enumerate(zip(d,p,strict=True)):
        code=emit(f'{i:03d}',z,node)
        body+=code
        count+=certify(z,node)['L']
        if count>=150 or i==len(d)-1:
            name='TBatch%02d'%len(chunks)
            (base/(name+'.lean')).write_text(header+body+'\nend Hobbs.MiddleGraph\n',encoding='utf8')
            chunks.append(name)
            print(name,i,count,len(body))
            count=0;body=''
    (base/'TTests.lean').write_text(''.join('import Hobbs.R2.'+s+'\n' for s in chunks),encoding='utf8')
