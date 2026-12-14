"""Run after lake build from the unpacked project root, with assertions on."""
from pathlib import Path
import tempfile,subprocess,re,sys
if not __debug__: raise RuntimeError("Enable assertions")
sys.stdout.reconfigure(encoding='utf-8')
names=["Cho.problem49","Cho.symmetry","Cho.reciprocal","Cho.S_twice","Cho.R_twice","Cho.commuting","Cho.encode_decode","Cho.decode_encode","Cho.direct","Cho.point_weight","Cho.bridge_law","Cho.mirror_law","Cho.multivariate","Cho.parts_total","Cho.fixed_criterion","Cho.colors"]
sources=sorted(Path('.').glob('*.lean'))
assert len(sources)==12
for p in sources:
    assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|run_tac|implemented_by)\b',p.read_text(encoding="utf-8")),p
code="import Cho\n"+''.join(f"#check {n}\n#print axioms {n}\n" for n in names)
code+="""
open Cho Cho.H
def examplePath : H 5 1 :=
  dn (up (dn (up (up nil)) ⟨true,0,by decide⟩ false)) ⟨false,1,by decide⟩ false
def ex : Match 5 1 := decode examplePath
#eval ex.val
#eval (S ex).val
#eval (R ex).val
#eval (score ex,score (S ex),score (R ex))
#eval ((S ex).val == [Letter.edge 1 false false, Letter.edge 0 false true,
  Letter.dot, Letter.dot, Letter.dot])
#eval (allM 5 1).length
#eval (List.range 5).map fun n => ((List.range (n+1)).map fun k => (allM n k).length).sum
"""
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
assert 'true\n240\n[1, 1, 5, 13, 73]' in log.replace('\r','')
print("Declared results checked:",len(names))
