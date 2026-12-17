"""Reproduce the published certificate from an extraction, with assertions on."""
from pathlib import Path
import hashlib,sys,subprocess,os
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
os.chdir(base)
os.environ['LEAN_NUM_THREADS']='1'
os.environ['LEAN_PATH']=str(base)
for line in Path('SHA256SUMS').read_text('ascii').splitlines():
    d,p=line.split('  ',1)
    assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==d,p
def run(*a,folder=base):
    print('Running',*a[1:],flush=True)
    s=subprocess.check_output(a,cwd=folder).decode('utf8').replace('\r','')
    print(s,flush=True)
    return s
def py(path):
    p=Path(path)
    return run(sys.executable,'-B',p.name,folder=p.parent)
if '--extended' in sys.argv:
    for s in ('global/Trees.py','global/Sectors.py','enhanced/Audit.py','enhanced/Center.py'):
        py(s)
    print('Auxiliary checks passed')
    sys.exit(0)
assert 'version 4.33.1,' in run('lean','--version')
run(sys.executable,'-B','crt/Produce.py')
s=run('lean','-j1','-M2000','-o','TritCost.olean','TritCost.lean')
for name in ['localTypes','period','overhead','intervals','totals']:
    assert "'TritCost."+name+"' " in s
assert 'sorry' not in s and 'native_decide' not in s
assert 'replaying TritCost\n'in run('leanchecker','-v','TritCost')
print('Kernel replay passed',flush=True)
assert '8 types, 40 residues, 186 trits.' in py('crt/Local157.py')
c=py('crt/CRT.py')
assert '4372 92 4558' in c and c.count('1365 24 1551')==11
assert 'cyclic tree checks 240' in c and '1781 32 113 135 -4688 -9376' in c
assert 'all 148 coefficients match scaled cyclic control' in py('crt/Integration.py')
print('All main checks passed',flush=True)
