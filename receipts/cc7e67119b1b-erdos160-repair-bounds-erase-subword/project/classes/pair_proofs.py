from pathlib import Path
import tempfile,subprocess,hashlib,time,json,sys
from next_class import model
root=Path(__file__).parent
def main():
 output=Path(sys.argv[3])
 prior={r['class'] for r in map(json.loads,output.read_text().splitlines())} if output.exists() else set()
 for w in sorted({min(x,x[::-1]) for x in (root/'size17.txt').read_text().split()}):
  if w in prior:continue
  t=time.monotonic();rules,n=model(w,15)
  data=('p cnf %d %d\n'%(n,len(rules))+''.join(' '.join(map(str,row))+' 0\n' for row in rules)).encode()
  with tempfile.TemporaryDirectory() as d:
   d=Path(d);cnf=d/'pair.cnf';proof=d/'pair.lrat';cnf.write_bytes(data)
   r=subprocess.run([sys.argv[1],'-q','--lrat','--binary=false',str(cnf),str(proof)],capture_output=True);assert r.returncode==20 and b'UNSATISFIABLE' in r.stdout
   q=subprocess.run([sys.argv[2],str(cnf),str(proof)],capture_output=True,check=True);assert b'c VERIFIED' in q.stdout
   rec=dict(result='VERIFIED',cnf=hashlib.sha256(data).hexdigest(),lrat=hashlib.sha256(proof.read_bytes()).hexdigest(),bytes=proof.stat().st_size,seconds=round(time.monotonic()-t,3));rec['class']=w
  with output.open('a') as f:print(json.dumps(rec),file=f)
if __name__=='__main__':main()
