"""Audit the local proof endpoints with the pinned Lean kernel."""
from pathlib import Path
import re, subprocess, sys
if not __debug__: raise RuntimeError("Enable assertions")
modules=["Delta","Digits","Origin","Split","Frames","Equal","Recursion","PrimeRows"]
endpoints=["Rows.main_bijection","Rows.iff_unique_preimage","Rows.inverse_forward","Rows.forward_inverse","Rows.decode_cyclic","Rows.recursive_step","Rows.peel_step","Rows.inverse_step","Rows.local_unique","Rows.prep_read","Rows.distinct_read","Rows.same_read","Rows.same_ann","Rows.bridge_read","Wheel.uniqueRotation","Rows.budget_bound"]
more="""Wheel.topDigit Wheel.readGaps Wheel.gapComplete Wheel.gapCarry Wheel.jetsEquiv
Wheel.unpackPeriodic Wheel.packedSum Wheel.encodePeriodic Rows.normalizeLow Rows.recover_normal
Rows.showF_unique Rows.assemble_read Rows.tail_read Rows.fits_aligned Rows.sync_forward
Rows.sync_read Rows.same_cell Rows.frame_ann Rows.distinct_ann Rows.path_turn Rows.path_stab
Rows.route_read Rows.route_ann Rows.tagged_injective Rows.decode_send Rows.send_decode
Rows.paste_exists Rows.glue_self Rows.row_inverse Rows.correct_mod Rows.orbit_eq Rows.direct_rule
Rows.recursive_base Rows.budget_step Rows.direct Rows.recursive Rows.stepCodec Rows.engine Rows.liftEngine""".split()
names=endpoints+more
assert len(set(names))==len(names)
for name in modules:
    b=Path(name+'.lean').read_text(encoding="utf-8-sig")
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b',b),name
cmd="import PrimeRows\n" + "".join("#print axioms "+n+"\n" for n in names)
p=subprocess.run(["lean","--stdin"],input=cmd.encode(),capture_output=True)
log=p.stdout.decode("utf8")+p.stderr.decode("utf8")
sys.stdout.reconfigure(encoding='utf-8')
print(log)
p.check_returncode()
for n in names:
    h=re.search(re.escape("'"+n+"' depends on axioms: [")+r'([^\]]*)\]',log)
    assert ("'"+n+"' does not depend on any axioms" in log or
        h and set(h.group(1).split(', ')) <= {'propext','Quot.sound','Classical.choice'}),n
print("Pass:",len(names),"endpoints")
