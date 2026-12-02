"""Certify strict excess over n+1 at every residual modulus using grouped rows."""
from fractions import Fraction as F
from pathlib import Path
import runpy
w=Path(__file__).parent
core=runpy.run_path(str(w/'trace-cover.py'));factor=core['factor'];trace=core['trace'];phi=core['phi']
from math import prod
rows=[tuple(map(int,l.split())) for l in (w/'strong-candidates.tsv').read_text().splitlines()];total=0
with (w/'strong-cover.tsv').open('w') as f:
 for idx,(m,low,high) in enumerate(rows):
    R=prod(F(p+1,p-1) for p,_ in factor(m));C=(R+3)*phi(m);n=low
    while n<=high:
        v=trace(m,n)-(n+1)*phi(m);assert v>0,(m,n,v)
        last=min(n+(v*C.denominator-1)//C.numerator,high);print(m,n,v,last,file=f);n=last+1;total+=1
    if idx%4000==0:print(idx,m,total,flush=True)
print('Certified strict normalized trace > n+1 across',len(rows),'moduli in',total,'intervals.')
