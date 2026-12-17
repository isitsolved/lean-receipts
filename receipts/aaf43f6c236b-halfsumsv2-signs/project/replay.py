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
    modules=['Design','Rows','Density','Bounds','Field8','Cyclic','Refined']
    for stem in modules:
        src=Path(stem+'.lean').read_text(encoding='utf8')
        assert not re.search(r'\b(sorry|axiom|admit|native_decide|run_tac|implemented_by|unsafe|sorryAx)\b',src)
        ns=re.search(r'(?m)^namespace (\w+)',src)[1]
        if stem=='Field8':ns+='.F'
        names+=[ns+'.'+n for n in re.findall(r'(?m)^theorem (\w+)',src)]
    assert len(set(names))==len(names)==29
    run(['lake','build'])
    env['LEAN_PATH']=str(Path.cwd()/'.lake/build/lib/lean')
    Path('Audit.lean').write_bytes(('import Refined\nimport Density\nimport Cyclic\n'+''.join('#print axioms '+n+'\n' for n in names)).encode())
    s=run(['lean','-j1','Audit.lean'])
    for n in names:
        if f"'{n}' does not depend on any axioms"in s:continue
        m=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",s)
        assert m and set(m[1].split(', '))<={'propext','Classical.choice','Quot.sound'},n
    s=run(['leanchecker','-v']+modules)
    for m in modules:assert 'replaying '+m+'\n'in s
    print('Kernel verification passed for all seven modules and 29 theorem declarations.')
if __name__=='__main__':
    assert set(sys.argv[1:])<=set(['--lean-only','--data-only']) and len(sys.argv)<=2
    for line in (base/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        h,k=line.split('  ')
        assert sha(base/k)==h,k
    with tempfile.TemporaryDirectory(dir=base)as tmp:
        for f in base.iterdir():
            if f.suffix in ('.lean','.toml','.py','.cpp','.hpp') or f.name in ('lean-toolchain','pairs.json'):shutil.copyfile(f,Path(tmp)/f.name)
        os.chdir(tmp)
        env=dict(os.environ,LEAN_NUM_THREADS='1')
        env.pop('LEAN_PATH',None)
        try:
            if '--lean-only'not in sys.argv:
                for s in ['Pure','Radical','Weak','Strong','Deep','Design','Height','Tables','Recover','RawPair']:run([sys.executable,'-B',s+'.py'])
                for k in ['density.json','height.json','example.json','Design.lean','Rows.lean']:assert sha(Path(k))==sha(base/k),k
                if os.name=='nt':
                    run(['leanc','-std=c++17','-O3','-fno-exceptions','-DSMALL','Towers.cpp','-o','towers.exe'])
                    exe='towers.exe'
                else:
                    run(['c++','-std=c++17','-O3','Towers.cpp','-o','towers'])
                    exe='towers'
                out=run([str(Path.cwd()/exe)])
                Path('rerun.txt').write_bytes(out.encode())
                run([sys.executable,'-B','Check.py','rerun.txt'])
                assert out.split()==(base/'checked.txt').read_text(encoding='ascii').split()
                print('All five output files match byte for byte.',flush=True)
            if '--data-only'not in sys.argv:check()
        finally:os.chdir(base)
