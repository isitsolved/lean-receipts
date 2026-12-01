import json,subprocess,sys
from pathlib import Path
from cores import split
N=int(sys.argv[1])
root=Path(__file__).resolve().parent
parts=split(list(range(1,N+1)),9)
best={0:(0,[])}
for group in sorted(parts,key=len):
    if len(group)<3:continue
    print('checking component of size',len(group),file=sys.stderr,flush=True)
    data=' '.join(map(str,group))+'\n'
    s=subprocess.check_output([str(root/'balanced')],input=data,text=True)
    for line in s.splitlines():
        n,c,*w=map(int,line.split())
        assert len(w)==c and max(map(abs,w))==n
        if n not in best or best[n][0]<c:best[n]=(c,w)
current=(0,[])
for n in range(1,N+1):
    if n in best and best[n][0]>current[0]:current=best[n]
    print(json.dumps({'n':n,'c':current[0],'witness':current[1]}))
