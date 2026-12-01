"""Replay all 510 exact minimum endpoints. Run after generating or unpacking the two input files."""
import gzip,json,math
from pathlib import Path
from replay390 import verify
w=Path(__file__).parent
rows=[json.loads(l) for l in (w/'endpoints-3-512.jsonl').read_text().splitlines()]
with gzip.open(w/'endpoint-lower-pivots.jsonl.gz','rt') as f:lower=[json.loads(l) for l in f]
assert [r['n'] for r in rows]==[r['n'] for r in lower]==list(range(3,513))
for r,cert in zip(rows,lower):
 n=r['n'];m=r['f'];W=r['w']
 assert cert['f']==m and W==sorted(set(W)) and W[0]>n and W[-1]==m and math.prod(W)==math.factorial(n)
 verify(n,m-1,cert['pivots'])
 if n%25==0:print(n,m,flush=True)
print('All 510 minima verified by witness products and exhaustive negative certificate replay.',flush=True)
