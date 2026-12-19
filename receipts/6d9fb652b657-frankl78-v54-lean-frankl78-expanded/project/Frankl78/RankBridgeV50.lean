import Frankl78.RankSoundV50
import Frankl78.RankBatchV50
import Frankl78.RankBridgeV49
namespace Frankl78.Rank50
open CrownDomain48 Rank49
set_option maxHeartbeats 3000000
variable {α : Type*} [DecidableEq α]
theorem covered_sound {x : Key} (hx : x ∈ covered) :
    joint x = 1 ∧ Check (toRank x) := by
  have h := List.all_eq_true.mp covered_valid x hx
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,sound h.2⟩

def remaining : List Key := Rank49.remaining.filter (fun x => !covered.contains x)
theorem remaining_nodup : remaining.Nodup := Rank49.remaining_nodup.filter _
theorem remaining_iff (x : Key) :
    x ∈ remaining ↔ x ∈ Rank49.remaining ∧ x ∉ covered := by
  simp [remaining]

def CrownResidual (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h →
    ∀ y∈rootVarying F R.z,(impSuccV23 F y).card=0 →
      (lower F R.z).card≤2*freq (lower F R.z) y → 1≤(crownJointV25 F R.z y).card →
      CrownScalar R.k R.j (activeGround F).card (crownJointV25 F R.z y).card R.h
        (if R.j=0 then 0 else R.g) (freq F y) (crownLeftV25 F R.z y).card
        (crownRightV25 F R.z y).card (crownTailV25 F R.z y).card →
      anchorKey R y ∈ remaining →
      ((crownJointV25 F R.z y).card≠1 ∨
        (¬RankOneCheckV26 (rootRankOneKeyV26 R y) ∧ ¬RankOneCheckV27 (rootRankOneKeyV26 R y))) → False

theorem to_previous (O : CrownResidual α) : Rank49.CrownResidual α := by
  intro F R hn hj hl y hy hy0 hhalf hpos H hm hfail
  apply O F R hn hj hl y hy hy0 hhalf hpos H _ hfail
  refine (remaining_iff _).mpr ⟨hm,?_⟩
  intro h
  obtain ⟨hr,hc⟩ := covered_sound h
  rw [(actual_key R hpos H).2] at hc
  exact impossible R hn hj hl hy hy0 hhalf hr hc

#print axioms to_previous

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem remaining_length : remaining.length = 340 := by decide +kernel
theorem remaining_one : remaining.filter (fun x => joint x == 1) ==
    [] := by decide +kernel
#print axioms remaining_one
end Frankl78.Rank50
