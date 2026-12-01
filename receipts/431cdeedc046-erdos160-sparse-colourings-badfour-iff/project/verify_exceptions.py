"""Check every claimed exceptional row, omitted position and degree certificate."""
from pathlib import Path
import json
r=Path(__file__).parent
rows=[tuple(range(a,a+4*d,d)) for d in range(1,26) for a in range(1,79-3*d)]
assert len(rows)==len(set(rows))==975
def bad(w):
    return {q for q in rows if len({w[i-1] for i in q})<=2}
examples=json.loads((r/'single-row-witnesses.json').read_text());single=set()
for v in examples:
    w=v['word'];q=tuple(v['positions']);assert len(w)==78 and set(w)==set('0123456') and bad(w)=={q};single.add(q)
assert len(single)==5 and {q for q in rows if q[1]-q[0]==25}.issubset(single)
holes=json.loads((r/'single-position-witnesses.json').read_text());assert len(holes)==52
for s,w in holes.items():
    h=int(s);assert len(w)==78 and w.count('.')==1 and w[h-1]=='.' and set(w)==set('0123456.')
    assert all(h in q or len({w[i-1] for i in q})>=3 for q in rows)
incident=json.loads((r/'incident-family.json').read_text())['27']['words'];assert len(incident)==8
for h,words in [(27,incident),(52,[w[::-1] for w in incident])]:
    seen=set()
    for w in words:
        assert len(w)==78 and set(w)==set('0123456');faults=bad(w);assert faults and not seen.intersection(faults) and all(h in q for q in faults);seen.update(faults)
print('Verified five single-row deletions, 52 single-position deletions and two eight-word incidence certificates.')
