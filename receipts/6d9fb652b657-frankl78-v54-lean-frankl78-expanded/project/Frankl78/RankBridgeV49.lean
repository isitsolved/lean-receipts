import Frankl78.RankSoundV49
import Frankl78.RankCoverageV49
import Frankl78.CrownScreenV48

namespace Frankl78.Rank49
open CrownDomain48
variable {α : Type*} [DecidableEq α]
set_option maxHeartbeats 3000000

theorem covered_sound {x : Key} (hx : x ∈ covered) :
    joint x = 1 ∧ RankOneCheckV27 (toRank x) := by
  have h := List.all_eq_true.mp covered_valid x hx
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,sound h.2⟩

def keep (x : Key) : Bool := !(joint x == 1 && covered.contains x)
def remaining : List Key := positiveKeys.filter keep
theorem remaining_nodup : remaining.Nodup := positive_nodup.filter _
theorem remaining_iff (x : Key) :
    x ∈ remaining ↔ x ∈ positiveKeys ∧ x ∉ covered := by
  rw [remaining,List.mem_filter]
  by_cases h : x ∈ covered
  · simp [keep,(covered_sound h).1,h]
  · simp [keep,h]

theorem actual_key {F : Family α} (R : Root F) {y : α}
    (hpos : 1≤(crownJointV25 F R.z y).card)
    (H : CrownScalar R.k R.j (activeGround F).card (crownJointV25 F R.z y).card R.h
        (if R.j=0 then 0 else R.g) (freq F y) (crownLeftV25 F R.z y).card
        (crownRightV25 F R.z y).card (crownTailV25 F R.z y).card) :
    anchorKey R y ∈ positiveKeys ∧ toRank (anchorKey R y) = rootRankOneKeyV26 R y := by
  obtain ⟨hm,ha,hb,hB⟩ := (positive_iff _ _ _ _ _ _ _ _ _ _).mp ⟨hpos,H⟩
  refine ⟨hm,?_⟩
  unfold toRank anchorKey rootRankOneKeyV26
  rw [hB,ha,hb]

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

theorem to_previous (O : CrownResidual α) : ScreenResidual α := by
  intro F R hn hj hl y hy hy0 hhalf hpos H _ hfail
  have ha := actual_key R hpos H
  apply O F R hn hj hl y hy hy0 hhalf hpos H _ hfail
  refine (remaining_iff _).mpr ⟨ha.1,?_⟩
  intro h
  obtain ⟨hr,hc⟩ := covered_sound h
  rw [ha.2] at hc
  exact hfail.elim (fun hne => hne hr) (fun hno => hno.2 hc)

#print axioms to_previous
end Frankl78.Rank49
