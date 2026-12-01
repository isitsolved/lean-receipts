"""Verify completeness at 17+14 and seven-colour exclusion for every pair attaining 31."""
from pathlib import Path
import tempfile,hashlib,subprocess,json,time,sys
from next_class import model
from high_pairs import complete
root=Path(__file__).parent
def run():
 solver,checker=sys.argv[1:3];dest=Path(sys.argv[3])
 known={r['key'] for r in map(json.loads,dest.read_text().splitlines())} if dest.exists() else set()
 pairs=[tuple(s.split()) for s in (root/'all-pairs31.txt').read_text().splitlines()]
 def jobs():
    for a in sorted({min(w,w[::-1]) for w in (root/'size17.txt').read_text().split()}):
        rules,n=model(a,14)
        for u,b in pairs:
            if u==a:rules.append([-(i+1) if b[i]=='1' else i+1 for i in range(78)])
        yield 'list-'+a,rules,n
    for a,b in pairs:
        rules,_=complete(a,b,7);yield 'seven-'+a+b,rules,max(abs(lit) for rule in rules for lit in rule)
 for key,rules,n in jobs():
    if key in known:continue
    data=('p cnf %d %d\n'%(n,len(rules))+''.join(' '.join(map(str,row))+' 0\n' for row in rules)).encode()
    with tempfile.TemporaryDirectory() as d:
        d=Path(d);cnf=d/'pair.cnf';proof=d/'proof.lrat';cnf.write_bytes(data)
        r=subprocess.run([solver,'-q','--lrat','--binary=false',str(cnf),str(proof)],capture_output=True);assert r.returncode==20 and b'UNSATISFIABLE' in r.stdout,key
        r=subprocess.run([checker,str(cnf),str(proof)],capture_output=True,check=True);assert b'c VERIFIED' in r.stdout
        rec=dict(key=key,status='VERIFIED',cnf=hashlib.sha256(data).hexdigest(),lrat=hashlib.sha256(proof.read_bytes()).hexdigest(),bytes=proof.stat().st_size)
    with dest.open('a') as f:print(json.dumps(rec),file=f)
if __name__=='__main__':run()
