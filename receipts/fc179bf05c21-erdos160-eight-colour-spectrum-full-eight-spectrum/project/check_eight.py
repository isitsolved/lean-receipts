"""Verify the complete eight-colour spectrum by direct subset enumeration."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

def verify(source):
    n, k = source['n'], source['palette']; assert (n,k)==(78,8)
    triples={t for t in combinations(range(n),3) if t[1]-t[0]==t[2]-t[1]}
    fours=[q for q in combinations(range(n),4) if q[1]-q[0]==q[2]-q[1]==q[3]-q[2]]
    extendible={t for q in fours for t in combinations(q,3)} & triples
    possible=triples-extendible
    reached=Counter()
    for i,w in enumerate(source['colourings']):
        assert len(w)==n and all(type(x) is int and 0<=x<k for x in w)
        assert all(len({w[p] for p in q})>=3 for q in fours),('invalid colouring',i)
        targets={t for t in triples if w[t[0]]==w[t[1]]==w[t[2]]}
        reached.update(targets|{tuple(n-1-p for p in reversed(t)) for t in targets})
    assert set(reached)==possible, ('missing',sorted(possible-set(reached)))
    assert len(fours)==975 and len(possible)==254
    print(f'{len(source["colourings"])} colourings; {len(fours)} four-term progressions per colouring; all {len(possible)} possible monochromatic triples represented.')
    print('Blocked triples by common difference:',dict(sorted(Counter(t[1]-t[0] for t in reached).items())))

if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('eight78.json').read_text()))
