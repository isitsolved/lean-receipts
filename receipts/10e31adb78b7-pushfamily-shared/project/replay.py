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
for py in ['RealBraid.py','ShortWords.py','Nielsen.py','Genus.py','fixed.py','Inertia.py','encode.py']:
    run(sys.executable,'-B',py)
exe=base/('witness.exe' if os.name=='nt' else 'witness')
run(os.environ.get('CC','clang'),'-O3','-std=c99','Witness.c','-o',str(exe))
out=run(str(exe))
assert 'PASS 34512896 on 66 cycles, connected, overlap 1' in out
assert 'overlap 187710907 1' in out
assert [l[6:] for l in out.splitlines() if l.startswith('cycle ')]==Path('cycles.txt').read_text('ascii').splitlines()
from collections import Counter
lens=Counter(int(l.split()[1]) for l in Path('cycles.txt').read_text('ascii').splitlines())
assert lens==Counter([27411471,6298291,173332,1895,564161,425,55684,4602,363,2370,204]+[1]*39+[2]*5+[3]*7+[7]*4)
for mod,ns,num in [('Block','Block',7),('Push','Push',6),('Inertia','PushInertia',4),('RealCount','RealCount',6),('Triple','BraidProof',14)]:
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
print('PASS:',nproof,'Lean theorems and the 66-cycle certificate.')
