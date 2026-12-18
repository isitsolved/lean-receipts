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
import json
from Reps import points
from LevelCheck import verify_level,sums,fast
from Split import run as conics
from pathlib import Path
assert not any(f in sys.argv for f in ['-O','-OO'])
run(os.environ.get('CC','clang'),'-O3','-std=c99','CurveScan.c','-o',str(base/'CurveScan.exe'))
conics()
for p in (3,5):
    V,F,_=points(p)
    X=[sum(t*256**(i+1) for i,t in enumerate(v)) for v in V]
    for mod,key,expected in [('Sextic','X',X),('Sextic','F',F),('Match','T',F)]:
        row,=[s for s in Path(mod+'.lean').read_text('utf8').splitlines() if s.startswith('def '+key+str(p)+' ')]
        assert json.loads(row.split(':=')[1])==expected
verify_level(512,sums if '--slow' in sys.argv else fast)
for mod,ns,num in [('Sextic','Sextic',4),('Match','LocalMatch',7),('Bridge','Joint',6)]:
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
print('PASS:',nproof,'Lean theorems and 514938 checked exclusions.')
