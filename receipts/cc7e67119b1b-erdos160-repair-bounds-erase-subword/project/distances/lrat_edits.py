"""Generate and independently verify one fixed-insertion SAT proof at each location."""
from pathlib import Path
import tempfile,time,subprocess,hashlib,sys,json
from pysat.card import CardEnc,EncType
from edits import N,K,seed,x,clauses
def model(h,budget,mode):
    top,rules=clauses(mode)
    mismatches=[-x(i,seed[i-(i>h)]) for i in range(N) if i!=h]
    card=CardEnc.atmost(lits=mismatches,bound=budget,encoding=EncType.seqcounter,top_id=top)
    rules.extend(card.clauses)
    return ('p cnf %d %d\n'%(card.nv,len(rules))+''.join(' '.join(map(str,row))+' 0\n' for row in rules)).encode()
def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for buf in iter(lambda:f.read(1<<20),b''):h.update(buf)
    return h.hexdigest()
def main():
    cadical,checker=sys.argv[1:3];dist=int(sys.argv[3]);output=Path(sys.argv[4])
    start=int(sys.argv[5]) if len(sys.argv)>5 else 0
    known={r['insertion'] for r in map(json.loads,output.read_text().splitlines())} if output.exists() else set()
    for i in range(N):
        h=(start+i)%N
        if h in known:continue
        t=time.monotonic();cnf=model(h,dist,'pair')
        with tempfile.TemporaryDirectory(prefix='iis160-edit-lrat-') as td:
            td=Path(td);source=td/'edit.cnf';proof=td/'edit.lrat';source.write_bytes(cnf)
            sat=subprocess.run([cadical,'-q','--lrat','--binary=false',str(source),str(proof)],capture_output=True)
            if sat.returncode==10:
                literals={int(z) for l in sat.stdout.decode().splitlines() if l.startswith('v ') for z in l[2:].split()}
                w=[next(c for c in range(K) if x(i,c) in literals) for i in range(N)]
                from edits import aps,root
                assert all(len({w[p] for p in q})>=3 for q in aps)
                (root.parent/'witness78.json').write_text(json.dumps(w)+'\n');print('WITNESS',flush=True);return
            assert sat.returncode==20 and b'UNSATISFIABLE' in sat.stdout
            check=subprocess.run([checker,str(source),str(proof)],capture_output=True,check=True)
            assert b'c VERIFIED' in check.stdout
            r=dict(insertion=h,distance=dist,result='VERIFIED',cnf=hashlib.sha256(cnf).hexdigest(),lrat=digest(proof),bytes=proof.stat().st_size,seconds=round(time.monotonic()-t,3))
        with output.open('a') as f:print(json.dumps(r),file=f)
        print(h,r['seconds'],r['bytes'],flush=True)
if __name__=='__main__':main()
