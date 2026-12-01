"""Expand one polynomial factor at a time; compare every coefficient with the row recurrence."""
from collections import Counter
from math import isqrt,prod,factorial
from pathlib import Path
import json
base=Path(__file__).parent
S=[2,3,5,7,11,13,17,19,23]
def verify(n,m,want,record):
    omissions=sorted(set(range(n+1,m+1))-set(want));seen=set();indices=[];caps=[0]*9
    for a in omissions:
        for i,q in enumerate(S):
            if a%q:continue
            p=a//q
            if p<=max(23,isqrt(m)) or any(not p%v for v in range(2,isqrt(p)+1)):continue
            r=n//p
            if 1<=r<=13 and m//p==2*r+1:
                assert p not in seen;seen.add(p);indices.append(r);caps[i]+=1
    assert len(seen)==record['marked']
    indices.sort();remaining=[sum(r<q<=2*r+1 for r in indices) for q in S]
    states={tuple([0]*9):1}
    for r in indices:
        eligible=[i for i,q in enumerate(S) if r<q<=2*r+1]
        for i in eligible:remaining[i]-=1
        products=Counter()
        for state,v in states.items():
            for i in eligible:
                if state[i]>=caps[i]:continue
                row=list(state);row[i]+=1
                if all(k+s>=c for k,s,c in zip(row,remaining,caps)):products[tuple(row)]+=v
        states=products
    assert states=={tuple(caps):record['orbit']}
rows=[json.loads(l) for l in (base/'endpoints-3-512.jsonl').read_text().splitlines()]
pos=json.loads((base/'2045-exact.json').read_text())[0];rows.append(dict(n=2045,f=4130,w=pos['w']))
results=json.loads((base/'switch-orbits.json').read_text());assert len(results)==len(rows)
for r,res in zip(rows,results):
    assert (r['n'],r['f'])==(res['n'],res['m']);verify(r['n'],r['f'],r['w'],res)
print('All',len(rows),'orbits agreed under direct labeled polynomial expansion.')
