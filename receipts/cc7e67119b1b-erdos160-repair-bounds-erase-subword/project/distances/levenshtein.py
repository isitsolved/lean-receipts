"""One-sided Tseitin encoding of a bounded edit path to an unrestricted 78-word."""
from functools import lru_cache
from pathlib import Path
import tempfile,subprocess,json,time,sys,hashlib
from edits import N,K,seed,x,aps,clauses,root
from lrat_edits import digest

def edit_graph(top,rules,source,n,dist,choose):
    truth=top+1;top=truth;rules.append([truth])
    def add(lits):
        if truth in lits:return
        lits=set(lits)-{-truth}
        if not any(-a in lits for a in lits):rules.append(sorted(lits))
    @lru_cache(None)
    def state(i,j,e):
        nonlocal top
        if abs(i-j)>e or e<0:return -truth
        if max(i,j)<=e or i==0 or j==0:return truth
        delete=state(i-1,j,e-1);insert=state(i,j-1,e-1);sub=state(i-1,j-1,e-1)
        match=state(i-1,j-1,e);colour=choose(j-1,source[i-1]);top+=1;here=top
        add([-here,delete,insert,sub,match]);add([-here,delete,insert,sub,colour])
        return here
    endpoint=state(len(source),n,dist);add([endpoint]);return top

def model(dist,mode):
    top,rules=clauses(mode);top=edit_graph(top,rules,seed,78,dist,x)
    return ('p cnf %d %d\n'%(top,len(rules))+''.join(' '.join(map(str,row))+' 0\n' for row in rules)).encode()

def main():
    ca,chk,mode=sys.argv[1:4];output=Path(sys.argv[4])
    for dist in map(int,sys.argv[5:]):
        if output.exists() and any(r['distance']==dist and r['mode']==mode for r in map(json.loads,output.read_text().splitlines())):continue
        cnf=model(dist,mode);start=time.monotonic()
        with tempfile.TemporaryDirectory(prefix='iis160-edit-path-') as td:
            td=Path(td);source=td/'distance.cnf';proof=td/'distance.lrat';source.write_bytes(cnf)
            sat=subprocess.run([ca,'-q','--lrat','--binary=false',str(source),str(proof)],capture_output=True)
            if sat.returncode==10:
                literals={int(z) for l in sat.stdout.decode().splitlines() if l.startswith('v ') for z in l[2:].split()}
                w=[next(c for c in range(K) if x(i,c) in literals) for i in range(N)]
                assert all(len({w[p] for p in q})>=3 for q in aps)
                (root.parent/'witness78.json').write_text(json.dumps(w)+'\n');print('WITNESS',w,flush=True);return
            assert sat.returncode==20 and b'UNSATISFIABLE' in sat.stdout
            check=subprocess.run([chk,str(source),str(proof)],capture_output=True,check=True)
            assert b'c VERIFIED' in check.stdout
            rec=dict(mode=mode,distance=dist,result='VERIFIED',cnf=hashlib.sha256(cnf).hexdigest(),lrat=digest(proof),bytes=proof.stat().st_size,seconds=round(time.monotonic()-start,2))
        with output.open('a') as f:print(json.dumps(rec),file=f)
        print(rec,flush=True)
if __name__=='__main__':main()
