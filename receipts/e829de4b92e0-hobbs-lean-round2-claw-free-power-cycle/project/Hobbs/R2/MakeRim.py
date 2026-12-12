"""Emit proof traces for the rim rule interpreter. The Lean checker
constructs every affine expression by inspecting a bridge word."""
import json,gzip,sys
from pathlib import Path
from itertools import product, permutations, combinations
base=Path(__file__).resolve().parent
src=base.parents[1]/'inputs'
if not src.exists(): src=base.parents[3]/'outputs'/'hobbs-checked'/'checks'
sys.path.insert(0,str(src/'inputs'))
import verify_weighted as vw

def roles(t,w,z):
    active={}
    options=[]
    num=0
    def add(role,n=1,i=0):
        nonlocal num
        for j in range(i,i+n):
            active[num]=(role,j)
            num+=1
    def choice(role):
        nonlocal num
        branches=z.splits[len(options)]
        for b in branches:
            for r in b:
                assert r==num
                num+=1
        options.append(role)
    def limited(role):
        add(role,2)
        choice(role)
    add('.rim',3)
    for i in range(len(w)):add(f'(.slot {i})',3)
    gs=[[i for i,v in enumerate(w) if v==j] for j in range(len(t))]
    for r,(kind,g) in enumerate(zip(t,gs)):
        for i,j in combinations(g,2):
            role=f'(.leg {i} {j})'
            add(role,3)
            if kind in 'mr':
                add(role,3,3)
                if kind=='r':choice(role)
                else:add(role,2,6)
            else:
                limited(f'(.alt {i} {j})')
                limited(f'(.alt {j} {i})')
        if len(g)>2:
            for i,j,k in permutations(g,3):
                if i<j:add(f'(.triangle {i} {j} {k})')
            add(f'(.tour {r})')
            choice(f'(.tour {r})')
            if len(g)==4:choice(f'(.tree {r})')
    for j,k in permutations([i for i,v in enumerate(t) if v=='r'],2):
        a,b=gs[j]
        i,l=gs[k]
        if a<i<b<l or i<a<l<b:continue
        if a<i<l<b:add(f'(.outside {a} {b} {k})')
        else:add(f'(.outside {b} {a} {k})')
    for count in (2,3):
        for groups in combinations(gs,count):
            for pairs in product(*(combinations(g,2) for g in groups)):
                for arcs in vw.boundary_arcs(pairs):
                    label=','.join(f'({a},{b})' for a,b in arcs)
                    limited(f'(.joint [{label}])')
    assert list(active)==z.base and num==z.excess and len(options)==len(z.splits)
    add('.bill')
    return active,options

def witness(t,w,z,flag,node):
    base,options=roles(t,w,z)
    used=set()
    def collect(p):
        if p[0]>=0:used.update(p[::2])
        else:
            for c in p[1:]:collect(c)
    collect(node)
    active=[r for r in z.base+([z.excess] if flag else []) if r in used]
    fixed='['+','.join(f'({base[r][0]},{base[r][1]})' for r in active)+']'
    def emit(p,ctx):
        if p[0]>=0:
            vals=[f'({ctx.index(i)},{v})' for i,v in zip(p[::2],p[1::2],strict=True)]
            return '(.endAt ['+','.join(vals)+'])'
        s=-1-p[0]
        args=[emit(c,ids+ctx) for c,ids in zip(p[1:],z.splits[s],strict=True)]
        result='(.endAt [])'
        for v in reversed(args):
            result=f'(.fork (.choice {options[s]}) {v} {result})'
        return result
    return fixed,emit(node,active)

def format_word(t,w):
    kinds=[dict(r=1,m=2).get(i,int(i) if i.isdigit() else 0) for i in t]
    return '⟨'+str(kinds).replace(' ','')+','+str(list(w)).replace(' ','')+'⟩'

header='''import Hobbs.R2.HRules
import Hobbs.R2.WTable
namespace Hobbs.RimWord.Model
open Hobbs.Expressions
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option Elab.async false
'''

def emit(i,t,w,flag,tree):
    token=f'{i:03d}'
    z=vw.Constraints(t,w)
    vw.verify_proof(z,tree,flag)
    facts,proof=witness(t,w,z,flag,tree)
    return f'''
def hm{token} : List (Ask × Nat) := {facts}
def hp{token} : Proof Ask := {proof}
theorem h{token} : ¬ Possible {format_word(t,w)} {str(bool(flag)).lower()} :=
  exclude _ _ hm{token} hp{token} (by decide +kernel)
'''

def main():
    records=[json.loads(x) for x in (src/'correspondence.jsonl').read_text('utf8').splitlines()]
    with gzip.open(src/'inputs'/'uniform.json.gz','rt') as f:proofs=json.load(f)
    counts={k:0 for k in proofs}
    payloads=[]
    for i,item in enumerate(records):
        t,w=item['types'],item['word']
        flag,tree=proofs[t][counts[t]]
        counts[t]+=1
        assert item['with_excess']==flag
        payloads.append(emit(i,t,w,flag,tree))
    assert len(payloads)==840
    for b in range(21):
        s=header+''.join(payloads[b*40:(b+1)*40])
        chain='(fun _ h => by contradiction)'
        for i in reversed(range(40*b,40*b+40)):
            chain=f'(cons h{i:03d}\n    {chain})'
        s+=f'''
theorem rules{b:02d} : Refuted table{b:02d} :=
  {chain}

end Hobbs.RimWord.Model
'''
        (base/f'HBatch{b:02d}.lean').write_text(s,encoding='utf8')
        print(b,len(s),flush=True)

if __name__=='__main__': main()
