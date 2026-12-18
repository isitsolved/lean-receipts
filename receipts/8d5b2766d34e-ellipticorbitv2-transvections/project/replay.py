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
for mod,ns,num in [('EllProof','EllProof',15),('Passport','Passport',5),('Inner','InnerHurwitz',7),('Elliptic','EllipticMatch',9),('LocalImage','InnerHurwitz.LocalImage',10),('Nodal','EllipticMatch',6),('Five','EllipticMatch',4),('Expand','EllipticMatch',4),('Eleven','EllipticMatch',4)]:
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
for p,flag in [('Check','genus 199'),('Nine','SL2(8) witness'),('Inner','-699214519467/62748517'),('Elliptic','cases 388'),('LocalImage','Obstruction at 5')]:
    assert flag in run(sys.executable,'-B',p+'.py')
assert '19300' in run(sys.executable,'-B','Height.py')
assert 'height 1000000 survivors 3 [(0, 1), (1, 1), (3, 1)]' in run(sys.executable,'-B','ConicSieve.py','1000000','check')
manifest()
print('PASS:',nproof,'Lean theorems, braid orbits, degree-nine enumeration, inner formulas and local checks.')
