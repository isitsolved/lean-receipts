from fractions import Fraction as F
from pathlib import Path
from math import floor
from dusart_cert import log_bounds
from shortage_weighted import fails
C=F(4029639598,25970038185)
rows=[tuple(map(int,l.split())) for l in Path('sharp-survivors.tsv').read_text().splitlines()]
valid=[]; rejected=[]
for n,upper in rows:
    a,b=log_bounds(F(n))
    low=floor(C*n/b);hi=floor(C*n/a);assert low==hi and hi<=upper
    k=fails(n,hi)
    if k is None:valid.append((n,hi))
    else:rejected.append((n,hi,k))
Path('sharp-weighted.tsv').write_text(''.join(f'{n} {h}\n' for n,h in valid))
Path('sharp-rejected.tsv').write_text(''.join(f'{n} {h} {k}\n' for n,h,k in rejected))
print('precise survivors',len(valid),'last twenty',valid[-20:])
