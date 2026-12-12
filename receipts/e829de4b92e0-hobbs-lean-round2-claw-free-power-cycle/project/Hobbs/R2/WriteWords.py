"""Write explicit circular words in the checked correspondence order."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
INPUT = ROOT.parents[1] / "inputs/correspondence.jsonl"
if not INPUT.exists(): INPUT = ROOT.parents[3] / "outputs/hobbs-checked/checks/correspondence.jsonl"
KIND = {'r': 1, 'm': 2, '3': 3, '4': 4}

def rows():
    for i,line in enumerate(INPUT.read_text(encoding='utf8').splitlines()):
        r = json.loads(line)
        assert r['index']==i
        yield tuple(KIND[t] for t in r['types']), tuple(r['word']), bool(r['with_excess'])

def show(xs):
    return '['+','.join(map(str,xs))+']'

def write_table(data):
    assert len(data)==840
    lines = ['import Hobbs.R2.Word', '',
        '/-! The 840 cases, in certificate index order. A true flag permits',
        'the budget violation in the corresponding contradiction. -/',
        'namespace Hobbs.RimWord','']
    names = []
    for i in range(21):
        name = f'table{i:02}'
        names.append(name)
        lines.append(f'def {name} : List (Word × Bool) := [')
        lines.append(',\n'.join(f'  (⟨{show(t)},{show(w)}⟩,{str(f).lower()})' for t,w,f in data[40*i:40*i+40])+']')
    lines += ['', 'def layers : List (List (Word × Bool)) := ['+','.join(names)+']',
              'def table : List (Word × Bool) := layers.flatten', '', 'end Hobbs.RimWord', '']
    (ROOT / 'WTable.lean').write_text('\n'.join(lines),encoding='utf8')


from itertools import combinations
from functools import lru_cache

def inserts(k,n,w):
    if not n:
        yield w
    elif not w:
        yield (k,)*n
    else:
        for rest in inserts(k,n-1,w):
            yield (k,)+rest
        for rest in inserts(k,n,w[1:]):
            yield (w[0],)+rest

@lru_cache(None)
def canon(kinds, w):
    ids = {t:[i for i,b in enumerate(kinds) if b==t] for t in set(kinds)}
    # The labels are reindexed in the supplied type order.
    def one(reverse,s):
        view = w[::-1] if reverse else w
        view = view[s:] + view[:s]
        todo = {k:iter(v) for k,v in ids.items()}
        ns = {}
        labels = [0]*len(kinds)
        for x in view:
            if x not in ns:
                i=ns[x]=next(todo[kinds[x]])
                labels[i]=x
        return tuple(ns[x] for x in view), tuple(labels), reverse, s
    return min(one(r,s) for r in [0,1] for s in range(len(w)))

def make_probe(data):
    lookup = {(t,w):(idx,f) for idx,(t,w,f) in enumerate(data)}
    @lru_cache(None)
    def witness(t,w):
        for n in range(len(t),0,-1):
            for pick in combinations(range(len(t)),n):
                t0 = tuple(t[i] for i in pick)
                retag = {x:i for i,x in enumerate(pick)}
                proj = tuple(retag[x] for x in w if x in retag)
                v,A,rev,offset=canon(t0,proj)
                row = lookup.get((t0,v))
                if not row or (row[1] and n!=len(t)): continue
                back = tuple(pick[i] for i in A)
                code = row[0] + rev*1024 + offset*2048 + sum(x << (16+4*i) for i,x in enumerate(back))
                assert code < 2**64
                return code
        raise RuntimeError((t,w))
    return witness

def steps(data):
    search = make_probe(data)
    for k,w,flag in [((),(),True)]+data:
        codes = []
        if flag:
            for t in range(1,min(k,default=4)+1):
                proofs=[search(k+(t,),child) for child in inserts(len(k),max(t,2),w)]
                codes.append(sum(code << (64*i) for i,code in enumerate(proofs)))
        yield codes

def write_checks(proofs):
    def batch(i,rows,codes):
        return f"def witness{i} : List (List Nat) := {str(codes).replace(' ','')}\ntheorem verified{i} : checkBatch {rows} witness{i} = true := by decide +kernel\n"
    header=['import Hobbs.R2.WCheck','','namespace Hobbs.RimWord','set_option Elab.async false','set_option maxRecDepth 16384','set_option maxHeartbeats 64000000','']
    for k in range(7):
        lines = header[:]
        if k==0:
            lines.append(batch("Base","[(empty,true)]",proofs[:1]))
        for i in range(k*3,k*3+3):
            tag = f'{i:02}'
            refs = []
            for j in range(0,40,4):
                name=tag+f"_{j:02}"
                refs.append(name)
                lines.append(batch(name,f"((table{tag}.drop {j}).take 4)",proofs[1+40*i+j:5+40*i+j]))
            lines.append(f"def witness{tag} := " + ' ++ '.join('witness'+r for r in refs))
            term = "verified"+refs[-1]
            for r in reversed(refs[:-1]):
                term=f"joinBatches verified{r} ({term}) rfl"
            lines.append(f"theorem verified{tag} : checkBatch table{tag} witness{tag} = true :=\n  {term}\n")
        lines+=['end Hobbs.RimWord','']
        (ROOT / f'WData{k}.lean').write_text('\n'.join(lines),encoding='utf8')

if __name__=='__main__':
    import sys
    data = list(rows())
    write_table(data)
    sys.set_int_max_str_digits(0)
    proofs=list(steps(data))
    write_checks(proofs)
