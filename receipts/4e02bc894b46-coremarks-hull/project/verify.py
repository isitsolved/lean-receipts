"""Reproduce all data, excluding the nonessential floating-point diagnostic."""
from pathlib import Path
import subprocess,sys
if not __debug__: raise RuntimeError("Enable assertions")
for cmd,name in [('orders.py','orders.log'),('finite.py','finite.csv'),('law.py','law.log'),('law.py 160 900','extended.log')]:
    lines=subprocess.check_output([sys.executable,'-B',*cmd.split()],text=True).splitlines()
    ref=Path(name).read_text(encoding="utf-8").splitlines()
    if name in ['law.log','extended.log']:
        assert len(lines)==len(ref) and lines[-1].startswith('uncertainty below')
        lines,ref=lines[:-1],ref[:-1]
    assert ref==lines and len(lines)>0
    print(name,"OK",flush=True)
