"""Run from a fresh extraction. Python 3.11+, Lean 4.33.1 with Std."""
from pathlib import Path
import hashlib,os,re,sys,subprocess
if not __debug__:raise SystemExit("Enable assertions")
os.chdir(Path(__file__).resolve().parent)
env=dict(os.environ,LEAN_PATH=str(Path.cwd()),LEAN_NUM_THREADS="1")
def run(cmd):
    print(*cmd,flush=True)
    p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    s=p.stdout.decode('utf8','replace').replace('\r','')
    print(s,flush=True)
    p.check_returncode()
    return s
for row in Path('SHA256SUMS').read_text(encoding="utf8").splitlines():
    d,p=row.split('  ')
    assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==d,p
assert 'version 4.33.1,'in run(['lean','--version'])
mods=['Permutation','Smith','Product','JointLift','JointCopies','Transfer','Spectrum']
names=[]
for stem in mods:
    s=Path(stem+'.lean').read_text(encoding='utf8')
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|run_tac|implemented_by|unsafe|sorryAx)\b',s)
    ns='SmithPerm' if stem=='Permutation' else ('JointLift' if stem in ['JointLift','JointCopies','Transfer'] else 'Smith')
    names.extend(ns+'.'+x for x in re.findall(r'(?m)^theorem ([\w.]+)',s))
    run(['lean','-j1','-M2000','-o',stem+'.olean',stem+'.lean'])
assert len(names)==len(set(names))==29
source=''.join('import '+s+'\n' for s in mods)+''.join('#print axioms '+n+'\n' for n in names)
Path('Audit.lean').write_bytes(source.encode())
log=run(['lean','-j1','Audit.lean'])
for n in names:
    if f"'{n}' does not depend on any axioms" in log:continue
    m=re.search(re.escape(f"'{n}' depends on axioms: [")+r'([^\]]*)\]',log)
    assert m and set(m[1].split(', '))<={'Classical.choice','Quot.sound','propext'},n
out=run(['leanchecker','-v',*mods])
for m in mods:assert 'replaying '+m+'\n'in out
print('Seven modules and 29 named theorems verified.')
