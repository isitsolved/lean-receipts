from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path
import json,subprocess,sys
from cores import split
from blocked_groups import groups

def input_for(ds,best):
    distinct=[]
    for pos,raw in groups(ds):
        summands=defaultdict(list)
        for value,local in raw:summands[local].append(value)
        reps={}
        for local,v in summands.items():
            mask=sum(1<<j for i,j in enumerate(pos) if (local>>i)&1)
            signature=tuple(sorted(v))
            if signature not in reps or reps[signature].bit_count()<mask.bit_count():reps[signature]=mask
        distinct.append(list(reps.items()))
    sides=[[],[]];counts=[1,1]
    for g in sorted(distinct,key=lambda g:-sum(len(s) for s,m in g)):
        i=0 if counts[0]<=counts[1] else 1
        sides[i].append(g);counts[i]*=sum(len(s) for s,m in g)
    lines=[str(best)]
    for side in sides:
        lines.append(str(len(side)))
        for g in side:
            lines.append(str(len(g)))
            for s,m in g:lines.append(' '.join(map(str,(m,len(s),*s))))
    return '\n'.join(lines)+'\n'

def witness(ds):
    # Compute signed block totals and recover one global choice on a much smaller common grid.
    # The retained local masks must contain every selected denominator in their block.
    layers=groups(ds)
    current={0:[]}
    for pos,opts in layers:
        full=(1<<len(pos))-1
        reachable=[s for s,m in opts if m==full]
        nxt={}
        for s in reachable:
            for t,old in current.items():nxt.setdefault(s+t,old+[s])
        current=nxt
    if 0 not in current:raise ValueError('no witness')
    targets=current[0];weights=lcm(*ds)
    H=normalizer(ds)
    signs={}
    for (pos,_),target in zip(layers,targets):
        for v in product((-1,1),repeat=len(pos)):
            if sum(a*(weights//ds[i]) for a,i in zip(v,pos))==target*H:
                signs.update(zip(pos,v));break
        else:raise ValueError(('unrealized block',pos,target))
    result=[ds[i]*signs[i] for i in range(len(ds))]
    assert sum((Fraction(1,x) for x in result),Fraction())==0
    return result

def normalizer(ds):
    from blocked_groups import pivots
    from math import prod
    blocks,_=pivots(ds)
    return prod(h for _,h,_ in blocks)

if __name__=='__main__':
    root=Path(__file__).parent
    start,last=map(int,sys.argv[1:3])
    table=[json.loads(i) for i in Path(sys.argv[3]).read_text().splitlines()] if start>1 else []
    best=table[-1]['c'] if table else 0;w=table[-1]['witness'] if table else []
    for n in range(start,last+1):
        for ds in split(list(range(1,n+1)),9):
            if len(ds)<=best or n not in ds:continue
            if len(ds)>63:raise ValueError('mask limit')
            args=input_for(ds,best)
            c,mask,tests=map(int,subprocess.check_output([str(root/'unique')],input=args,text=True).split())
            print(n,len(ds),best,c,tests,file=sys.stderr,flush=True)
            if c>best:
                by=[k for i,k in enumerate(ds) if (mask>>i)&1];w=witness(by);best=c
        print(json.dumps({'n':n,'c':best,'witness':w}),flush=True)
