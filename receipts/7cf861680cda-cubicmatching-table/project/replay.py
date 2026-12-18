"""Run in the unzipped directory with Lean 4.33.1 on PATH."""
from pathlib import Path
import hashlib,os,re,subprocess,sys
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
os.chdir(base)
os.environ['LEAN_NUM_THREADS']='1'
os.environ['LEAN_PATH']=str(base)
def manifest():
    for line in Path('SHA256SUMS').read_text('ascii').splitlines():
        h,n=line.split('  ',1)
        assert hashlib.sha256(Path(n).read_bytes()).hexdigest()==h,n
def run(*a):
    print('Running',*a,flush=True)
    s=subprocess.run(a,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=s.stdout.decode('utf8','replace').replace('\r','')
    print(out,flush=True)
    s.check_returncode()
    return out
manifest()
assert 'version 4.33.1,' in run('lean','--version')
nproof=0
assert 'PASS conic genera' in run(sys.executable,'-B','ConicGenus.py')
assert 'coefficient checks passed' in run(sys.executable,'-B','Three.py')
for mod,ns,num in [('CubicDescent','CubicDescent',4),('Units','MatchUnit',5),('Valuation','MatchOrder',7),('Conic','Conic',5),('Three','Cubic3',5)]:
    src=Path(mod+'.lean').read_text('utf8')
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|run_tac|implemented_by|unsafe|sorryAx)\b',src)
    names=re.findall(r'(?m)^theorem (\w+)',src)
    assert len(set(names))==len(names)==num
    out=run('lean','-j1','-o',mod+'.olean',mod+'.lean')
    for n in names:
        line=next(s for s in out.splitlines() if s.startswith("'"+ns+"."+n+"' "))
        assert 'does not depend on any axioms' in line or set(line.split('[')[1].split(']')[0].split(', '))<={'propext','Quot.sound','Classical.choice'}
    assert 'replaying '+mod+'\n' in run('leanchecker','-v',mod)
    nproof+=num
manifest()
print('PASS:',nproof,'Lean theorems and cubic matching checks.')
if '--search' in sys.argv:
    assert 'PASS rectangular exclusion' in run(sys.executable,'-B','search.py','2500','10000','191')
