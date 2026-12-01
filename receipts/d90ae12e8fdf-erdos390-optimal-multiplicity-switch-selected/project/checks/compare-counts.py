from pathlib import Path
import json,runpy
w=Path(__file__).parent
first=[json.loads(l) for l in (w/'optimum-counts-3-512.jsonl').read_text().splitlines()]
second=[json.loads(l) for l in (w/'counts-crosscheck-3-512.jsonl').read_text().splitlines()]
assert [r['n'] for r in first]==list(range(3,513));assert [{k:r[k] for k in ('n','m','count')} for r in first]==second
fn=runpy.run_path(str(w/'count-minimum-replay.py'))['independent']
def read(name):return [tuple(map(int,l.split())) for l in (w/name).read_text().splitlines() if l.strip() and not l.startswith('#')]
a=read('original-successes.txt');b=read('original-counts.txt');assert len(a)==len(b)==82
for (idx,n),(idy,k) in zip(a,b):assert idx==idy and fn(n,2*n)==k,(n,k)
print('All 510 exact minimum-cap counts agreed between the two independent recurrences. All 82 historical counts agreed at cap 2n.')
