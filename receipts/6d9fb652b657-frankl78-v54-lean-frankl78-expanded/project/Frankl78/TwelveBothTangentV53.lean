import Frankl78.TrimSourceV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2600000

theorem trim12_source_freq_v53 (R : Root F) (hn : (activeGround F).card=12)
    (hs : ∀ p,Active F p→(impSuccV23 F p).card≤1) {x : α} (hx : x∈activeGround F) :
    freq (twelveTrimResidualV53 F) x + (if x∈crownSourcesV25 F then 4 else 0) ≤
      R.k-12+(twelveShortRowsV53 F).card := by
  have ht : twelveTrimCrownV53 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
  have h := freq_sdiff_exact_v8 ht x
  have he := freq_sdiff_exact_v8 (Finset.Subset.trans ht (root_actual_crown_subset_v23 R)) x
  have hp := source_loss_v53 R hs (mem_activeGround.mp hx)
  have hf := root_crown_freq_v23 R hx
  have hu : freq (twelveShortRowsV53 F) x ≤ (twelveShortRowsV53 F).card := Finset.card_filter_le _ _
  unfold twelveTrimResidualV53 twelveShortRowsV53 at *
  by_cases hm : x∈crownSourcesV25 F
  · have := Finset.card_pos.mpr (mem_crown_source_v25.mp hm).2
    rw [if_pos hm]
    omega
  rw [if_neg hm]
  omega

theorem trim12_source_count_v53 (R : Root F) (hn : (activeGround F).card=12)
    (hj : R.j=1) (hs : ∀ p,Active F p→(impSuccV23 F p).card≤1) :
    max 1 ((twelveTenRowsV53 F).card+2*(twelveShortRowsV53 F).card) ≤
      (crownSourcesV25 F).card := by
  let U := activeGround F
  have hsrc : crownSourcesV25 F⊆U := fun _ h=>(mem_crown_source_v25.mp h).1
  have heq : (∑ x∈U,(impSuccV23 F x).card)=(crownSourcesV25 F).card := by
    have h : (∑ x∈U,(impSuccV23 F x).card)=(∑ x∈U,(if x∈crownSourcesV25 F then 1 else 0 : ℕ)) := by
      apply Finset.sum_congr rfl
      intro x hx
      have := hs x (mem_activeGround.mp hx)
      by_cases h : x∈crownSourcesV25 F
      · have := Finset.card_pos.mpr (mem_crown_source_v25.mp h).2
        rw [if_pos h];omega
      rw [if_neg h]
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
        (fun hh=>h (mem_crown_source_v25.mpr ⟨hx,hh⟩)))
    rw [h,crown_sum_indicator_v25 hsrc,one_mul]
  have hr : crownRankSum (actualCrownV23 F)=∑ x∈U,freq (actualCrownV23 F) x :=
    crown_incidence_identity (fun _ hx => crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hd := Finset.sum_congr (s₁:=U) rfl (fun _ hx => root_crown_freq_v23 R hx)
  change _ = ∑ _x∈U,U.card at hd
  rw [Finset.sum_add_distrib,←hr,heq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
      show U.card=12 from hn] at hd
  have h := twelveTrim_shortfall_v53 R hn
  have hz : R.z∈crownSourcesV25 F := (root_source_marked_v25 R).mpr (by omega)
  have := Finset.card_pos.mpr ⟨_,hz⟩
  omega

theorem trim12_both_quad_v53 (R : Root F) (hn : (activeGround F).card=12)
    (_hk0 : R.k=37 ∨ R.k=38) (hj : R.j=1)
    (hsucc : ∀ p,Active F p→(impSuccV23 F p).card≤1) {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4) (i : ℕ) :
    let G := (F.erase ∅) \ twelveTrimCrownV53 F
    let a := (crownTriplesV22 G).card
    let S := (twelveTenRowsV53 F).card
    let t := (twelveShortRowsV53 F).card
    2*(2*(2*i+1)*4*C.card+(20*i-40)*max 1 (S+2*t)) ≤ 2*((12+12*t+5*a)*C.card+24*(i*(i+1)))+
      ((max 70 (40+21*S))*(∑ A∈G,(A.card-5))) := by
  let G := (F.erase ∅) \ twelveTrimCrownV53 F
  let H := twelveTrimResidualV53 F
  let S := (twelveTenRowsV53 F).card
  let t := (twelveShortRowsV53 F).card
  have h9 : ∀ A∈twelveTrimCrownV53 F, 9≤A.card := fun _ ha=>Nat.le_trans (by decide : 9≤10) (Finset.mem_filter.mp ha).2
  have hf : ∀ x∈activeGround F, freq H x + (if x∈crownSourcesV25 F then 4 else 0) ≤ R.k-12+t :=
    fun _ hx=>trim12_source_freq_v53 R hn hsucc hx
  have hcount := Nat.mul_le_mul_left (20*i-40) (trim12_source_count_v53 R hn hj hsucc)
  have hw := cut_source_quad_v53 R h9
    (fun _ ha _ hd he=>twelveTrim_upward_v53 R hn ha hd he) hf hs i
  have he : G=H.erase ∅ := by
    ext A
    simp [G,H,twelveTrimResidualV53,and_assoc,and_left_comm,and_comm]
  have ht : crownTriplesV22 H=crownTriplesV22 G := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [crownTriplesV22,h]
  have hn5 : H.filter (fun A=>5≤A.card)=G.filter (fun A=>5≤A.card) := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [h]
  have heq : (∑ A∈H,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [he]
    by_cases h0 : (∅ : Finset α)∈H
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  have hq : 2*(∑ A∈H,∑ T∈C,quadCutV51 (twelveTrimCrownV53 F) T A) ≤
      (max 70 (40+21*S))*(∑ A∈G,(A.card-5)) := by
    have h := Finset.sum_le_sum (s:=H) (fun A ha=>trim12_column_v53 R hn hs A
      (Finset.mem_sdiff.mp ha).1)
    rw [← Finset.mul_sum,← Finset.mul_sum,heq] at h
    exact h
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have htrim := twelveTrim_size_v53 R
  have hk := R.kBound
  have hk' := root_k_ge_32_v50 R
  have hl : (20*(R.k-12+t)+5*(crownTriplesV22 G).card+4)*C.card ≤
      (8*H.card + (12+12*t+5*(crownTriplesV22 G).card))*C.card :=
    Nat.mul_le_mul_right _ (by unfold H t; omega)
  change 8*H.card*C.card+2*(2*i+1)*4*C.card+(20*i-40)*(crownSourcesV25 F).card ≤
    (5*(4*(R.k-12+t))+(5*(crownTriplesV22 H).card+4))*C.card+2*(activeGround F).card*(i*(i+1))+
    (∑ A∈H,∑ T∈C,quadCutV51 (twelveTrimCrownV53 F) T A) at hw
  rw [ht,hn,show 5*(4*(R.k-12+t))+(5*(crownTriplesV22 G).card+4)=
      20*(R.k-12+t)+5*(crownTriplesV22 G).card+4 by omega] at hw
  rw [Nat.add_mul (8*H.card)] at hl
  dsimp only [H,twelveTrimResidualV53,G,S,t] at hw hq hl ⊢
  omega

theorem trim12_both_three_v53 (R : Root F) (hn : (activeGround F).card=12)
    (hk0 : R.k=37 ∨ R.k=38) {C : Family α} (hs : C⊆crownTriplesV22 F) (i : ℕ) :
    let G := (F.erase ∅) \ twelveTrimCrownV53 F
    let S := (twelveTenRowsV53 F).card
    let t := (twelveShortRowsV53 F).card
    3*(31*C.card+5*(2*i+1)*3*C.card) ≤ 3*(60*(i*(i+1))+10*t*C.card)+
       2*(max (6*S) (C.card+6)*(∑ A∈G,(A.card-5))) := by
  let G := (F.erase ∅) \ twelveTrimCrownV53 F
  let H := twelveTrimResidualV53 F
  let S := (twelveTenRowsV53 F).card
  let t := (twelveShortRowsV53 F).card
  have h9 : ∀ A∈twelveTrimCrownV53 F, 9≤A.card := fun _ ha=>Nat.le_trans (by decide : 9≤10) (Finset.mem_filter.mp ha).2
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-12+t := by
    intro x hx
    have := twelveTrim_freq_v53 R hn hx
    unfold H t
    omega
  have hw := weighted_sum_v51 R (fun _ h=>Nat.le_trans (by decide : 7≤9) (h9 _ h))
    (fun _ ha _ hd he=>twelveTrim_upward_v53 R hn ha hd he) hs hf i
  have he : G=H.erase ∅ := by
    ext A
    simp [G,H,twelveTrimResidualV53,and_assoc,and_left_comm,and_comm]
  have ht : crownTriplesV22 H=crownTriplesV22 G := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [crownTriplesV22,h]
  have hn5 : H.filter (fun A=>5≤A.card)=G.filter (fun A=>5≤A.card) := by
    rw [he]
    ext T
    by_cases h : T=∅ <;> simp [h]
  have heq : (∑ A∈H,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [he]
    by_cases h0 : (∅ : Finset α)∈H
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  have hq : 3*(∑ A∈H,∑ T∈C,cutChargeV51 (twelveTrimCrownV53 F) T A) ≤
      (max (6*S) (C.card+6))*(∑ A∈G,(A.card-5)) := by
    have h := Finset.sum_le_sum (s:=H) (fun A ha=>trim12_three_v53 R hn hs A
      (Finset.mem_sdiff.mp ha).1)
    rw [← Finset.mul_sum,← Finset.mul_sum,heq] at h
    exact h
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have htrim := twelveTrim_size_v53 R

  have hh : H.card+12=2*R.k+t := by unfold H t;omega
  change 8*H.card*C.card+5*(2*i+1)*3*C.card ≤
    (18*(R.k-12+t)+13)*C.card+_+_ at hw
  have hc' : (31+(18*(R.k-12+t)+13))*C.card ≤ (8*H.card+10*t)*C.card :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul 31,Nat.add_mul (8*H.card)] at hc'
  rw [hn] at hw
  dsimp only [H,twelveTrimResidualV53,G,S,t] at hw hq hc' ⊢
  omega

#print axioms trim12_both_three_v53
#print axioms trim12_both_quad_v53
end Frankl78
