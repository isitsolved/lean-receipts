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
out=run(sys.executable,'-B','Braid.py')
d=json.loads(out.splitlines()[-1])
assert len(d)==4 and d[:2]==d[2:]
for mod in ['Singer','Elations']:
    v={t.split()[1]:json.loads(t.split(':=',1)[1]) for t in Path(mod+'.lean').read_text(encoding='utf-8').splitlines() if t.startswith(('def G1 ','def G2 ','def W1 ','def W2 ','def A1 ','def A2 '))}
    for i,(G,w,A) in enumerate(d[:2],1):
        assert v['G'+str(i)]==[sum(m,[])for m in G] and v['A'+str(i)]==sum(A,[])
        if mod=='Singer':assert v['W'+str(i)]==w
run(sys.executable,'-B','Full.py')
from Check import np,verify,raw
from Chart import data,domain
with np.load('w16.npz',allow_pickle=False) as Z:
    A=Z['A'].astype(np.int64)
    W=Z['W']
assert np.array_equal(A,domain(16)) and len(A)==175884 and W[:,0].max()==139
h,r,b=data(A)
R=raw(A)
assert np.all(h==R[:,:3]-R[:,4:]) and np.all(r==R[:,3]) and np.all(b==R[:,4])
assert (3*b**2>7*(h*h).sum(1)-2*h.sum(1)**2).sum()==2714
if '--numpy' not in sys.argv:
    import Check
    from Box import finite
    run(os.environ.get('CC','clang'),'-O3','-std=c99','CurveScan.c','-o',str(base/'CurveScan.exe'))
    def check_fast(M,V,F):
        V,ix,back=np.unique(V,axis=0,return_index=True,return_inverse=True)
        assert np.array_equal(F,F[ix][back.reshape(-1)])
        assert np.array_equal(F[ix],finite(V,M.p))
        return len(V)
    Check.sums=check_fast
verify(16)
for mod,ns,num in [('Gram','Gram',12),('SeptOrder','SeptOrder',5),('Elations','Elations',8),('Singer','Singer',5)]:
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
print('PASS:',nproof,'Lean theorems and 175884 checked exclusions.')
