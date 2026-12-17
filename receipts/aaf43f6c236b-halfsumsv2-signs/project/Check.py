"""Verify the complete eight-column output of Towers.cpp. Python 3."""
import sys
from pathlib import Path
from collections import Counter

def check(lines):
    expected={}
    for i in range(1,5):
        row=(22,22,22,22) if i==1 else (21,22,21,22)
        for p in (11,13):
            for c in range(1,7 if i==4 else 2):
                for t in range(-1,7):
                    expected[(i,p,c,t)]=row
    found=Counter()
    for line in lines:
        if not line.strip():
            continue
        entry=tuple(map(int,line.split()))
        if expected.pop(entry[:4],None)!=entry[4:]:
            raise ValueError(f'Unexpected case or ranks in {line!r}')
        found[entry[4:]]+=1
    if expected:
        raise ValueError(f'Missing {len(expected)} cases')
    print('Verified',sum(found.values()),'cases')
    for key,v in sorted(found.items()):
        print(' '.join(map(str,key)), 'count',v)

if __name__=='__main__':
    check(sys.stdin if len(sys.argv)==1 else Path(sys.argv[1]).read_text('ascii').splitlines())
