"""Optional comparison with profiles.json and global.json from iis:2612.01571."""
import sys,json
from pathlib import Path
assert __debug__
def read(f):return json.loads(Path(f).read_bytes())
D=Path(sys.argv[1])
catalogue=read(D/'profiles.json')
globaltests=[u for u in read(D/'global.json') if u['b']==32]
assert len(globaltests)==2
idx={tuple(map(tuple,c['profile'])):i for i,c in enumerate(catalogue)}
assert len(idx)==len(catalogue)==157
for test in globaltests:
    kept=0
    for row in read('pairs.json')['at2']:
        m,h,t,r=[row[k]for k in 'mhtr']
        E=2**(m+3*r)
        F=7*2**t
        J=(8 if m and r==2 else 1)*2**h
        H=2*(E-1)+E-E//J+(7*E//16 if h and r==2 else 0)
        for k in ['point','line']:
            i=idx[tuple(map(tuple,row[k]))]
            assert [E,F,H]in catalogue[i]['closure'],(i,E,F,H)
            ok=[i,[E,F,H]]in test['pairs']
            assert ok==(row['a']>=(152 if test['real'] else 1))
            if k=='point':kept+=int(ok)
    print('real',test['real'],'retained',kept)
