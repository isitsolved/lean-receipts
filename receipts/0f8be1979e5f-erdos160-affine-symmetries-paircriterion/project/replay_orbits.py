"""Run the independent complete search for the prime-order symmetry cases."""
from itertools import combinations
from pathlib import Path
import json,subprocess,sys
from time import monotonic


def verify(word,mod,a,b,pat):
    n=len(word); assert n==78 and all(0<=c<sum(pat) for c in word)
    perm=[]
    for size in pat:
        off=len(perm);perm.extend(off+(i+1)%size for i in range(size))
    for i,c in enumerate(word):assert word[(a*(i+int(mod==79))+b)%mod-int(mod==79)]==perm[c]
    for pts in combinations(range(n),4):
        i,j,k,l=pts
        if j-i==k-j==l-k:assert len({word[p] for p in pts})>=3


def main():
    exe=sys.argv[1]; palette=int(sys.argv[2]) if len(sys.argv)>2 else 7
    cases=[(79,23,0),(78,1,26)]+[(78,55,b) for b in range(0,78,2)]
    pats=([1,3,3],[1,1,1,1,3],[1]*7) if palette==7 else ([1,1,3,3],[1]*5+[3],[1]*8)
    for mod,a,b in cases:
        for p in pats:
            start=monotonic();command=[exe,str(mod),str(a),str(b),''.join(map(str,p))]
            out=subprocess.check_output(command,text=True).split();status=out[0];assert status in ('SAT','UNSAT')
            row=dict(modulus=mod,multiplier=a,shift=b,cycles=p,result=status,nodes=int(out[1]),seconds=round(monotonic()-start,3))
            if status=='SAT':
                word=list(map(int,out[2:]));verify(word,mod,a,b,p);row['word']=word
                if palette==7:Path('witness78.json').write_text(json.dumps(word)+'\n')
            print(json.dumps(row),flush=True)
            if palette==8 and status=='SAT':break


if __name__=='__main__':main()
