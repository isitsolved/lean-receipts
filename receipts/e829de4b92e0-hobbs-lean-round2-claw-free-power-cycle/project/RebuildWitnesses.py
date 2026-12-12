"""Regenerate the published witnesses in an isolated directory and
compare the checked Lean sources byte for byte after line ending normalization."""
from pathlib import Path
import shutil,sys,subprocess
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
src=root/'Hobbs'/'R2'

def verify():
    with TemporaryDirectory(prefix='hobbs-gen-') as tmp:
        work=Path(tmp)
        # In the local workspace, the proof witnesses are next to the earlier audit.
        data=root/'inputs'
        if not data.exists():data=root.parents[1]/'outputs'/'hobbs-checked'/'checks'
        gen=work/'Hobbs'/'R2'
        gen.mkdir(parents=True)
        for f in src.glob('*.py'):
            shutil.copy2(f,gen/f.name)
        for name in ['verify_moves.py','transitions-full.json','maps.json','gproofs.jsonl',
                     'correspondence.jsonl','inputs/verify_weighted.py','inputs/uniform.json.gz']:
            out=work/'inputs'/name
            out.parent.mkdir(exist_ok=True,parents=True)
            shutil.copy2(data/name,out)
        for script in ['MakeTests','MakeDiagrams','MakeActions','MakeBudget','MakeRim','WriteWords']:
            print('Building',script,flush=True)
            subprocess.run([sys.executable,'-B','-S','-X','utf8',str(gen/(script+'.py'))],check=True,cwd=gen)
        n=0
        for f in sorted(gen.glob('*.lean')):
            if f.name=='TTests.lean':continue
            src_file=src/f.name
            if src_file.read_text(encoding='utf-8-sig')!=f.read_text(encoding='utf-8-sig'):
                raise AssertionError(f'Output mismatch: {f.name}')
            n+=1
        print('PASS:',n,'generated Lean files compared.')
if __name__=='__main__': verify()
