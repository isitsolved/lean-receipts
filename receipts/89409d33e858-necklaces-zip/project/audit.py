"""Run after lake build from the unpacked project root, with assertions on."""
from pathlib import Path
import tempfile,subprocess,re,sys
if not __debug__: raise RuntimeError("Enable assertions")
sys.stdout.reconfigure(encoding='utf-8')
names=["Necklace.standard","Necklace.independentRatio","Necklace.ratioShift","Necklace.allowed","Necklace.maskUnit","Necklace.matching_exists","Necklace.scan","Necklace.universal","Necklace.invToFlex","Necklace.one_iff","Necklace.doubleL_bij","Necklace.unshift","Necklace.posed1165","Necklace.posed1167","Necklace.posed1168","Necklace.posed1169"]
sources=sorted(Path('.').glob('*.lean'))
assert len(sources)==4
for p in sources:
    assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|run_tac|implemented_by)\b',p.read_text(encoding="utf-8")),p
code="import Necklaces\n"+''.join(f"#check {n}\n#print axioms {n}\n" for n in names)
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/'Audit.lean'
    path.write_text(code,encoding="utf-8")
    p=subprocess.run(['lake','env','lean',str(path)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=p.stdout.decode("utf-8")
    print(log)
    p.check_returncode()
for n in names:
    h=re.search(re.escape("'"+n+"' depends on axioms: [")+r'([^\]]*)\]',log)
    assert ("'"+n+"' does not depend on any axioms" in log or
            h and set(h.group(1).split(', ')) <= {'propext','Quot.sound','Classical.choice'}),n
print("Verified endpoints:",len(names))

