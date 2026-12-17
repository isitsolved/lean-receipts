"""Exact list of binary reductions in the totally real case and lookup for both signatures."""
from pathlib import Path
from collections import Counter
import json,sys
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent

from Candidate import pattern,bits,mul,div
def read(k):return json.loads((base/k).read_bytes())
rows=read('pairs.json')['at2']
patterns={(a,b):{tuple(map(tuple,k)):dict(items) for k,items in defs}
        for a,b,defs in read('masks.json')}
def filter73(coefficients,side='point',real=False,D=None,a=None,odd_index=False):
    """Monic integral coefficients, leading first. D is polynomial v2(disc), a the field exponent."""
    key=pattern(bits(coefficients))
    out={}
    for i,c in patterns[(152 if real else 1,side)].get(key,{}).items():
        e=rows[i]['a']
        if a is not None and a!=e:continue
        if odd_index and (c or D is not None and D!=e):continue
        if D is not None and (D<e+2*c or (D-e)%2):continue
        out[i]=c
    return out
def generate():
    irreducibles={d:[p for p in range(1<<d,2<<d)if all(div(p,q)[1]for q in range(2,2<<(d//2)))]for d in (1,2,7)}
    assert list(map(len,irreducibles.values()))==[2,1,18]
    byside={}
    for side in ['point','line']:
        found={}
        for i,row in enumerate(rows):
            if row['a']<152:continue
            # Deliberately use the individual irreducibles, not degree patterns.
            s={1}
            for e,f,_ in row[side]:
                vals=set()
                for d,primes in irreducibles.items():
                    if f%d:continue
                    for p in primes:
                        y=1
                        for _ in range(e*f//d):y=mul(y,p)
                        vals.add(y)
                s={mul(x,y) for x in s for y in vals}
            for x in s:found.setdefault(x,set()).add(i)
        out={}
        for x,S in sorted(found.items()):
            v=[(x>>j)&1 for j in range(73,-1,-1)]
            a=filter73(v,side,True)
            assert set(a)==S
            out[hex(x)]=a
        byside[side]=out
        print(side,len(out),Counter(min(a.values())for a in out.values()))
    P,L=map(set,byside.values())
    assert (len(P),len(L),len(P|L),len(P&L))==(480,600,1064,16)
    (base/'real-masks.json').write_bytes((json.dumps(byside,separators=(',',':'))+'\n').encode())
if __name__=='__main__':generate()
