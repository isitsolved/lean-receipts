import CapTraceCount101
import CapNoAdd101
namespace CapTraceMean101
open Filter Classical
noncomputable section

open CapVal101 CapAuxRows101 CapAuxHeight101 CapBits101 CapAD101
  CapTraceChart101 CapChordData101 CapAuxX101 CapTriWindow101 CapScaleVal101
set_option maxHeartbeats 1300000

def ChordGoal := ∀ D J:ℕ,2≤D → 0<J → Goal D J

theorem small (goal:ChordGoal) : SmallMean := by
  intro J C
  let D:=336*J*(2*C)+2
  have hd:2≤D:=by unfold D;omega
  have hi:0<D:=by omega
  have hc:=CapGermField101.complete_real
  obtain ⟨n,run⟩:=threshold (CapProjectionIX101.complete_roots hc)
    (CapProjectionIX101.complete_accumulates hc) J C D hd (by unfold D;omega)
  obtain ⟨m,sup⟩:=CapTraceCount101.sparse (CapNoAdd101.noDense Ref) hd
    (goal D _ hd (by positivity))
  refine ⟨(n+m)^2,?_⟩
  intro K _ W den big H low
  let B:=bundle W
  obtain ⟨φ⟩:=CapTraceField101.field K
  obtain ⟨Z⟩:=chart B φ
  have large : n+m≤B.ids.length := by
    apply (Nat.pow_le_pow_iff_left (show (2:ℕ)≠0 by decide)).mp
    exact Nat.le_trans big (CapTraceCount101.window_size B)
  exact run B (ffDiv K) den (by omega) (sup (real_frame B) Z (by omega)) H low

theorem physical (goal:ChordGoal) : CapProtect101.PhysicalAffine ℝ Ref :=
  CapTriBound101.physical (CapNoAdd101.noDense Ref) (small goal)


end
end CapTraceMean101
#print axioms CapTraceMean101.small
#print axioms CapTraceMean101.physical
