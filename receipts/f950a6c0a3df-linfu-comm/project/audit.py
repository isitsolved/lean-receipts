"""Run a local declaration audit. Invoke from the project root after lake build."""
from pathlib import Path
import tempfile,subprocess,re,sys
sys.stdout.reconfigure(encoding='utf-8')
names=["LF.comm","LF.identities","LF.pt_step","LF.it_step","LF.joint","LF.perms_ok","LF.inv_ok","LF.mex_spec","LF.distribution","LF.conjecture42","LF.six_statistics","LF.forward_inverse","LF.backward_inverse","LF.history_ok","LF.ht_step","LF.callan_histories"]
sources=sorted(Path('.').glob('*.lean'))
assert len(sources)==28
for p in sources:
    assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|run_tac|implemented_by)\b',p.read_text(encoding="utf-8")),p
code="import Callan\n#check LF.comm\n#print axioms LF.comm\n#check LF.identities\n#print axioms LF.identities\n#check LF.pt_step\n#print axioms LF.pt_step\n#check LF.it_step\n#print axioms LF.it_step\n#check LF.joint\n#print axioms LF.joint\n#check LF.perms_ok\n#print axioms LF.perms_ok\n#check LF.inv_ok\n#print axioms LF.inv_ok\n#check LF.mex_spec\n#print axioms LF.mex_spec\n#check LF.distribution\n#print axioms LF.distribution\n#check LF.conjecture42\n#print axioms LF.conjecture42\n#check LF.six_statistics\n#print axioms LF.six_statistics\n#check LF.forward_inverse\n#print axioms LF.forward_inverse\n#check LF.backward_inverse\n#print axioms LF.backward_inverse\n#check LF.history_ok\n#print axioms LF.history_ok\n#check LF.ht_step\n#print axioms LF.ht_step\n#check LF.callan_histories\n#print axioms LF.callan_histories\nopen LF\n#eval forward 5 [3,1,5,2,4]\n#eval backward 5 (forward 5 [3,1,5,2,4])\n#eval piScore 5 [3,1,5,2,4]\n#eval S 5 (forward 5 [3,1,5,2,4])\n#eval (List.range 9).map fun n => ((permutations n).length, (inversions n).length, (histories (alphabet n)).length)"
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/'Audit.lean'
    path.write_text(code,encoding="utf-8")
    log=subprocess.check_output(['lake','env','lean',str(path)]).decode("utf-8")
    print(log)
for name in names:
    h=re.search(re.escape("'"+name+"' depends on axioms: [")+r'([^\]]*)\]',log)
    assert h and set(h.group(1).split(', ')) <= {'propext','Quot.sound','Classical.choice'},name
print("Declared results checked:",len(names))
