"""Rebuild the two exhaustive searches and check public case records and both witnesses."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
from replay_orbits import verify
from proof_models import cases
from fourfold import groups,reflection,patterns


def main():
    root=Path(__file__).resolve().parent
    with TemporaryDirectory() as td:
        bins=[]
        for name in ['exact_orbits','row_checker']:
            exe=str(Path(td)/name);subprocess.run(['c++','-std=c++17','-O3',str(root/(name+'.cpp')),'-o',exe],check=True);bins.append(exe)
        tab=json.loads((root/'prime-threshold.json').read_text())
        for w in tab['ten']:verify(w,79,23,0,(1,3,3,3))
        def prime(exe_index):
            for pat,counts in tab['nine'].items():
                result=subprocess.check_output([bins[exe_index],'79','23','0',pat],text=True).split();assert result==['UNSAT',str(counts[exe_index])],(pat,result)
        def affine(filename,k,order,engine=0):
            data=[json.loads(s) for s in (root/filename).read_text().splitlines()]
            triples=[(1,)*(k-3*j)+(3,)*j for j in range(k//3+1)]
            expected=({(m,a,b,p) for m,a,b in [(79,23,0),(78,1,26)]+[(78,55,b) for b in range(0,78,2)] for p in triples}
                      if order==3 else {(78,a,b,p) for a,b in groups() if (a,b)<=reflection(a,b) for p in patterns(k)})
            assert len(expected)==len(data) and expected=={(r['modulus'],r['multiplier'],r['shift'],tuple(r['cycles'])) for r in data}
            for r in data:
                args=[bins[engine],str(r['modulus']),str(r['multiplier']),str(r['shift']),''.join(map(str,r['cycles']))];res=subprocess.check_output(args,text=True).split();assert res==['UNSAT',str(r['nodes'])],(args,res)
            return len(data)
        with ThreadPoolExecutor(max_workers=2) as pool:
            jobs=[pool.submit(prime,0),pool.submit(prime,1)];[job.result() for job in jobs]
        print('Two independent full nine-colour lower bounds and two positive ten-colour witnesses verified.',flush=True)
        with ThreadPoolExecutor(max_workers=2) as pool:
            tasks=[(f,pool.submit(affine,f,k,s,e)) for f,k,s,e in [('exact-threefold.jsonl',7,3,0),('exact-eight.jsonl',8,3,0),('exact-four-seven.jsonl',7,4,0),('exact-four-eight.jsonl',8,4,0),('row-eight.jsonl',8,3,1),('row-four-eight.jsonl',8,4,1)]]
            for f,job in tasks:print(f,job.result(),'instances verified',flush=True)


if __name__=='__main__':main()
