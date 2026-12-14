import Frankl78.ElevenTrimWeightV51
import Frankl78.ElevenTrimNumericV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2200000

/-- At 73 members the eleven-point branch with one common point and a
least frequency at most 27 cannot have outdegree at most one. No condition
on indegrees is required. -/
theorem root_eleven_trim_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=36) (hh : R.h≤27) (hj : R.j=1)
    (hsucc : ∀ p, Active F p → (impSuccV23 F p).card≤1) : False := by
  let B := elevenTrimCrownV51 F
  let G := (F.erase ∅) \ B
  let L := elevenShortRowsV51 F
  have h9 : ∀ A∈B,9≤A.card := fun _ h=>(Finset.mem_filter.mp h).2
  have hsub : B⊆actualCrownV23 F := Finset.filter_subset _ _
  have hb : B⊆F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R (hsub hA)⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : L.card+B.card=12 :=
    (Finset.card_sdiff_add_card_eq_card hsub).trans ((root_actual_crown_card_v23 R).trans (by omega))
  have hr : crownRankSum (actualCrownV23 F)≤8*L.card+crownRankSum B := by
    have he : (∑ A∈L,A.card)+crownRankSum B=crownRankSum (actualCrownV23 F) :=
      Finset.sum_sdiff (f:=Finset.card) hsub
    have h : (∑ A∈L,A.card) ≤ ∑ _A∈L,(8:ℕ) := by
      apply Finset.sum_le_sum
      intro A ha
      obtain ⟨hm,hb'⟩ := Finset.mem_sdiff.mp ha
      by_contra! h
      exact hb' (Finset.mem_filter.mpr ⟨hm,h⟩)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    omega
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  obtain ⟨hq,hq'⟩ := root_quad_cut_v49 R B hb h9
  obtain ⟨h1,h2⟩ := elevenTrim_loss_v51 R hn hk hh hj hsucc
  have h3 := elevenTrim_shortfall_v51 R hn
  let C := crownTriplesV22 G
  have hC : C⊆crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,hc⟩
  change 2*L.card+(elevenNineRowsV51 F).card+crownRankSum (actualCrownV23 F)≤121 at h3
  exact eleven_trim_numeric_v51 _ _ _ _ L.card (elevenNineRowsV51 F).card
    (by omega) (by omega) (by omega) (by omega) hle ht hq hq'
    (eleven_trim_weight_v51 R hn hk hC)

theorem root_eleven_36_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=36) (hh : 26≤R.h ∧ R.h≤27) (hj : R.j=1)
    (hsucc : ∀ p, Active F p → (impSuccV23 F p).card≤1) : False :=
  root_eleven_trim_v51 R hn hk hh.2 hj hsucc

#print axioms root_eleven_36_v51
end Frankl78
