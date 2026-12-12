"""Sequential local build, manifest check and kernel replay for this Lean project.
Run the build or replay through "lake env python Verify.py <mode>".
Only the Python standard library is used.
"""
from pathlib import Path
import argparse, hashlib, os, re, subprocess
from Dependencies import closure

root = Path(__file__).resolve().parent
target = 'HobbsSolution'
goal = 'Hobbs.claw_free_power_cycle'
lib = root / '.lake/build/lib/lean'

def check():
    data = (root/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines()
    seen=set()
    for line in data:
        expected, name=line.split('  ',1)
        path=(root/name).resolve()
        if not path.is_relative_to(root) or path in seen: raise ValueError(name)
        seen.add(path)
        if hashlib.sha256(path.read_bytes()).hexdigest()!=expected: raise ValueError(name)
    mods, _=closure(target)
    for path in mods.values():
        if path.resolve() not in seen: raise ValueError('Unlisted module '+str(path))
        content=path.read_text(encoding='utf-8-sig')
        for line in content.splitlines():
            if re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|extern|implemented_by|run_cmd)\b',line):
                raise ValueError(f'Unexpected token in {path}: {line[:90]}')
    print(f'PASS: {len(data)} digests, {len(mods)} local proof modules.')

def build(mods):
    for i,(m,f) in enumerate(mods.items()):
        print(f'[{i+1}/{len(mods)}] {m}', flush=True)
        o=lib/f.with_suffix('.olean')
        o.parent.mkdir(exist_ok=True,parents=True)
        subprocess.run(['lean','-o',str(o),str(f)],check=True)
    print('PASS: built',target)

def replay(mods):
    missing=[m for m,f in mods.items() if not (lib/f.with_suffix('.olean')).is_file()]
    if missing: raise FileNotFoundError('Compile the sources first. Missing: '+', '.join(missing))
    path=root/'.lake'/'hobbs-replay.txt'
    path.write_text('\n'.join(mods),encoding='ascii')
    subprocess.run(['lean','--run','ReplayLocal.lean',str(path),goal],check=True)

def main():
    os.chdir(root)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['check','build','replay','all'],nargs='?',default='check')
    mode=p.parse_args().mode
    check()
    if mode=='check': return
    os.environ.setdefault('LEAN_NUM_THREADS','1')
    os.environ['LEAN_PATH']=str(lib)+os.pathsep+os.environ.get('LEAN_PATH','')
    subprocess.run(['lean','--version'],check=True)
    mods,external=closure(target)
    if external!=['Mathlib.Algebra.BigOperators.Fin','Mathlib.Combinatorics.SimpleGraph.Acyclic',
                  'Mathlib.Tactic.Linarith','Std']: raise ValueError(external)
    if mode in ('build','all'): build(mods)
    if mode in ('replay','all'): replay(mods)

if __name__=='__main__':main()
