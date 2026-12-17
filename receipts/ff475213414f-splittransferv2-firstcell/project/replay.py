"""Reproduce the computations and recheck all Lean modules."""
from pathlib import Path
import tempfile,subprocess,hashlib,sys,os,re,shutil,time
if not __debug__:raise SystemExit('enable assertions')
base=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def run(cmd):
    print(time.asctime(),*cmd,flush=True)
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
    s=p.stdout.decode('utf-8','replace').replace('\r','')
    print(s,flush=True)
    p.check_returncode()
    return s
def check():
    assert 'version 4.33.1,'in run(['lean','--version'])
    names=[]
    modules=['JointLift','JointCopies','Transfer','Cells','Split','Flag','Field8','Plane']
    for stem in modules:
        src=Path(stem+'.lean').read_text(encoding='utf8')
        assert not re.search(r'\b(sorry|axiom|admit|native_decide|run_tac|implemented_by|unsafe|sorryAx)\b',src)
        ns=re.search(r'(?m)^namespace (\w+)',src)[1]
        if stem=='Field8':ns+='.F'
        names+=[ns+'.'+n for n in re.findall(r'(?m)^theorem (\w+)',src)]
    assert len(set(names))==len(names)==28
    run(['lake','build'])
    env['LEAN_PATH']=str(Path.cwd()/'.lake/build/lib/lean')
    Path('Audit.lean').write_bytes(('import Split\nimport Flag\nimport Plane\n'+''.join('#print axioms '+n+'\n' for n in names)).encode())
    s=run(['lean','-j1','Audit.lean'])
    for n in names:
        if f"'{n}' does not depend on any axioms"in s:continue
        m=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",s)
        assert m and set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'},n
    s=run(['leanchecker','-v']+modules)
    for m in modules:assert 'replaying '+m+'\n'in s
    print('Kernel verification passed for all eight modules and 28 theorem declarations.')
if __name__=='__main__':
    assert set(sys.argv[1:])<=set(['--lean-only','--data-only']) and len(sys.argv)<=2
    for line in (base/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,k=line.split('  ')
        assert sha(base/k)==h,k
    with tempfile.TemporaryDirectory(dir=base)as tmp:
        for f in base.iterdir():
            if f.suffix in ('.lean','.toml','.py') or f.name=='lean-toolchain':shutil.copyfile(f,Path(tmp)/f.name)
        os.chdir(tmp)
        env=dict(os.environ,LEAN_NUM_THREADS='1')
        env.pop('LEAN_PATH',None)
        try:
            if '--lean-only'not in sys.argv:
                for s in ['Symbols','Pairs','Masks','RealSearch','Incidence','Linked']:run([sys.executable,'-B',s+'.py'])
                for k in ['dual.json','pairs.json','masks.json','real-masks.json','incidence.json','linked.json','linked-real.json']:assert sha(Path(k))==sha(base/k),k
                print('All seven output files match byte for byte.',flush=True)
            if '--data-only'not in sys.argv:check()
        finally:os.chdir(base)
