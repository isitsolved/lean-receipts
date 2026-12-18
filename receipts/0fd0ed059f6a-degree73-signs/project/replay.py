"""Reproduce the certificate starting at the archive root."""
from pathlib import Path
import os,sys,hashlib,subprocess,re
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
os.chdir(base)
os.environ['LEAN_NUM_THREADS']='1'
os.environ['LEAN_PATH']=str(base)
def manifest():
    for line in Path('SHA256SUMS').read_text('ascii').splitlines():
        h,n=line.split('  ',1)
        assert hashlib.sha256(Path(n).read_bytes()).hexdigest()==h,n
manifest()
def run(*a,folder=base):
    print('Running',*a[1:],flush=True)
    s=subprocess.check_output(a,cwd=folder,stderr=subprocess.STDOUT).decode('utf8').replace('\r','')
    print(s,flush=True)
    return s
def py(path):
    p=Path(path)
    return run(sys.executable,'-B',p.name,folder=p.parent)
assert 'version 4.33.1,' in run('lean','--version')
py('realcut/Check.py')
py('realcut/lean/Generate.py')
assert Path('realcut/lean/Radial99.lean').read_bytes()==Path('Radial99.lean').read_bytes()
p=Path('projected')
for s in ('review/Cycles.py','angularreview/VerifyAngle.py','review/Audit.py','review/Saving.py',
          'review/Moments.py','angularreview/Band.py','review/Emit.py'):
    py(p/s)
assert (p/'ProjectedBudget.lean').read_bytes()==Path('ProjectedBudget.lean').read_bytes()
if '--search' in sys.argv:py(p/'AngularSieve.py')
manifest()
for name,ns,count in [('ProjectedBudget','Search73',26),('Energy','Joint73',5),('Radial99','Radial99',9)]:
    src=Path(name+'.lean').read_text('utf8')
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|run_tac|implemented_by|unsafe|sorryAx)\b',src)
    names=re.findall(r'(?m)^theorem (\w+)',src)
    assert len(set(names))==len(names)==count
    out=run('lean','-j1','-o',name+'.olean',name+'.lean')
    for n in names:
        ext=n=='signs' or n.startswith(('intervals','precision','linePrecision'))
        tail="' depends on axioms: [propext]" if ext else "' does not depend on any axioms"
        assert "'"+ns+'.'+n+tail in out,n
    assert 'replaying '+name+'\n' in run('leanchecker','-v',name)
py(p/'Translate.py')
manifest()
print('Checked 40 named theorems in three Lean modules and all external tests.')
