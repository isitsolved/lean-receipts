"""Run after lake build from the unpacked project root, with assertions on."""
from pathlib import Path
import tempfile,subprocess,re,sys
if not __debug__: raise RuntimeError("Enable assertions")
sys.stdout.reconfigure(encoding='utf-8')
names=["CS.edge_total","CS.marked_left","CS.right_profile","CS.forward_ok","CS.backward_ok","CS.inverse_spec","CS.maximum_pairs","CS.all_lengths","CS.swap_stats","CS.swap_profiles","CS.perms_ok","CS.problem218","CS.weighted","CS.symmetry","CS.schett_plane","CS.odd_pairs"]
sources=sorted(Path('.').glob('*.lean'))
assert len(sources)==12
for p in sources:
    assert not re.search(r'\b(sorry|admit|unsafe|axiom|native_decide|run_tac|implemented_by)\b',p.read_text(encoding="utf-8")),p
code="import Schett\n"+''.join(f"#check {n}\n#print axioms {n}\n" for n in names)
code+="""
open CS CS.Tree
def a : Tree := N E E
def ex : Tree := N (N a E) (N a E)
#eval forward ex
#eval inverse (forward ex)
#eval (mark ex,st ex,mark (flip ex),st (flip ex))
#eval (List.range 5).map fun i => groups (mult i) ex
#eval (List.range 5).map fun i => groups (mult i) (flip ex)
#eval (List.range 5).map fun i => (List.range 5).map (schett 4 i)
#eval (List.range 9).map fun n => ((trees n).length,(perms n).length)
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
assert '[5, 1, 2, 4, 3]' in log and '[2, 3, 5, 4, 1]' in log
print("Declared results checked:",len(names))
