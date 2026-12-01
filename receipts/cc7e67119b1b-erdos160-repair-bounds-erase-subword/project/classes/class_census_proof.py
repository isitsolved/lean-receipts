from pathlib import Path
from itertools import combinations
from pysat.card import CardEnc,EncType
import hashlib,json,subprocess,tempfile,sys,time
root=Path(__file__).parent
n=78;rows=[tuple(range(a,a+4*d,d)) for d in range(1,26) for a in range(78-3*d)]
triples=sorted({t for q in rows for t in combinations(q,3)})
def main():
 t=int(sys.argv[1]);file=Path(sys.argv[2]);words=set(file.read_text().split());words.update([w[::-1] for w in words]);assert all(len(w)==n and w.count('1')==t and all(sum(w[i]=='1' for i in q)<=2 for q in rows) for w in words)
 rules=[[-(i+1) for i in q] for q in triples]
 card=CardEnc.atleast(list(range(1,79)),t,top_id=n,encoding=EncType.totalizer);rules.extend(card.clauses)
 for w in sorted(words):rules.append([-(i+1) if c=='1' else i+1 for i,c in enumerate(w)])
 # If enumerating size 16, exclude the already certified larger size as well.
 if t==16:
  top=card.nv;upper=CardEnc.atmost(list(range(1,79)),16,top_id=top,encoding=EncType.seqcounter);top=upper.nv;rules.extend(upper.clauses)
 else:top=card.nv
 data=('p cnf %d %d\n'%(top,len(rules))+''.join(' '.join(map(str,r))+' 0\n' for r in rules)).encode();start=time.monotonic()
 with tempfile.TemporaryDirectory(prefix='iis160-class-lrat-') as td:
  td=Path(td);cnf=td/'classes.cnf';proof=td/'proof.lrat';cnf.write_bytes(data);q=subprocess.run([sys.argv[3],'-q','--lrat','--binary=false',str(cnf),str(proof)],capture_output=True);assert q.returncode==20 and b'UNSATISFIABLE' in q.stdout
  r=subprocess.run([sys.argv[4],str(cnf),str(proof)],capture_output=True,check=True);assert b'c VERIFIED' in r.stdout
  h=hashlib.sha256()
  with proof.open('rb') as f:
   for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
  result=dict(size=t,count=len(words),result='VERIFIED',cnf=hashlib.sha256(data).hexdigest(),lrat=h.hexdigest(),bytes=proof.stat().st_size,seconds=round(time.monotonic()-start,2));print(json.dumps(result),flush=True)
if __name__=='__main__':main()
