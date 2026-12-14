import Frankl78.CrownRemainingV48
import Frankl78.CrownPositiveSampleV48
import Frankl78.CrownPositiveMainV48

/-! The first single-joint certificate excludes one concrete positive
key. Every remaining key is also subject to the two rank bounds. -/
namespace Frankl78.CrownDomain48
variable {α : Type*} [DecidableEq α]

def sample : Key := (13,0,32,32,0,32,1)
def unscreened : List Key := positiveKeys.erase sample

theorem sample_mem : sample ∈ positiveKeys := by
  have hs : 1 ≤ (1 : ℕ) ∧ CrownScalar 32 0 13 1 32 0 32 18 18 14 := by
    unfold CrownScalar
    decide
  exact ((positive_iff _ _ _ _ _ _ _ _ _ _).mp hs).1

theorem unscreened_nodup : unscreened.Nodup := positive_nodup.erase sample

theorem unscreened_length : unscreened.length = 536 := by
  rw [unscreened,List.length_erase_of_mem sample_mem,positive_length]

theorem unscreened_iff (u : Key) :
    u ∈ unscreened ↔ u ≠ sample ∧ u ∈ positiveKeys :=
  positive_nodup.mem_erase_iff

/-- The seven coordinates determine the ranks and all three population
sizes in the nine-coordinate finite check. -/
theorem sample_rank_key {F : Family α} (R : Root F) {y : α}
    (hpos : 1≤(crownJointV25 F R.z y).card)
    (H : CrownScalar R.k R.j (activeGround F).card (crownJointV25 F R.z y).card R.h
        (if R.j=0 then 0 else R.g) (freq F y) (crownLeftV25 F R.z y).card
        (crownRightV25 F R.z y).card (crownTailV25 F R.z y).card)
    (he : anchorKey R y = sample) :
    (crownJointV25 F R.z y).card = 1 ∧
      rootRankOneKeyV26 R y = ⟨32,0,13,32,0,32,18,18,14⟩ := by
  obtain ⟨_,ha,hb,hB⟩ := (positive_iff _ _ _ _ _ _ _ _ _ _).mp ⟨hpos,H⟩
  simp only [anchorKey,sample,Prod.mk.injEq] at he
  obtain ⟨hn,hj,hh,hk,hg,hw,hr⟩ := he
  refine ⟨hr,?_⟩
  unfold rootRankOneKeyV26
  rw [hB,ha,hb,hg,hn,hj,hh,hk,hw,hr]

/-- The remaining obligation includes every multiple-joint case. A single
joint needs additional analysis only when neither finite check holds. -/
def ScreenResidual (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h →
    ∀ y∈rootVarying F R.z,(impSuccV23 F y).card=0 →
      (lower F R.z).card≤2*freq (lower F R.z) y → 1≤(crownJointV25 F R.z y).card →
      CrownScalar R.k R.j (activeGround F).card (crownJointV25 F R.z y).card R.h
        (if R.j=0 then 0 else R.g) (freq F y) (crownLeftV25 F R.z y).card
        (crownRightV25 F R.z y).card (crownTailV25 F R.z y).card →
      anchorKey R y ∈ unscreened →
      ((crownJointV25 F R.z y).card≠1 ∨
        (¬RankOneCheckV26 (rootRankOneKeyV26 R y) ∧ ¬RankOneCheckV27 (rootRankOneKeyV26 R y))) → False

theorem positive_of_screen (O : ScreenResidual α) : CrownPositiveV25 α := by
  apply crown_positive_from_residual_v48
  intro F R hn hj hl y hy hy0 hhalf hpos H hfail
  apply O F R hn hj hl y hy hy0 hhalf hpos H _ hfail
  refine (unscreened_iff _).mpr ⟨?_,((positive_iff _ _ _ _ _ _ _ _ _ _).mp ⟨hpos,H⟩).1⟩
  intro he
  obtain ⟨hr,hkey⟩ := sample_rank_key R hpos H he
  rcases hfail with hne|⟨h26,_⟩
  · exact hne hr
  · apply h26
    rw [hkey]
    exact rank_one_sample_v48

#print axioms sample_mem
#print axioms unscreened_nodup
#print axioms unscreened_length
#print axioms sample_rank_key
#print axioms positive_of_screen
end Frankl78.CrownDomain48
