"""Compute the exact local transitive dependency list of a Lean target."""
from pathlib import Path
import sys,re
def closure(target):
    mods={}
    external=set()
    def visit(m):
        if m in mods:return
        f=Path(m.replace('.','/')+'.lean')
        if not f.exists():
            if m.startswith("Hobbs"): raise FileNotFoundError(f)
            external.add(m)
            return
        s=f.read_text(encoding='utf-8-sig')
        for dep in re.findall(r'^import\s+([^\s]+)',s,re.M):
            visit(dep)
        mods[m]=f
    visit(target)
    return mods,sorted(external)
if __name__=='__main__':
    mods,external=closure(sys.argv[1])
    print(len(mods),external)
    print(' '.join(mods))
    for name,path in mods.items():
        s=path.read_text(encoding='utf-8-sig')
        for i,l in enumerate(s.splitlines(),1):
            if re.search(r'\b(unsafe|axiom|sorry|admit|native_decide|run_cmd|implemented_by|extern|elab|macro|opaque|partial)\b',l): print(f'{name}:{i}: {l[:120]}')
