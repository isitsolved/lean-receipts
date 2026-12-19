import Frankl78.Boundary63V50

/-! The same eleven-point argument survives two more rows because
a root outside the ordinary regime loses at least five incidences. The
matching bound absorbs at most one of those five in the actual crown. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

theorem actual_charge_row_65_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=32) (hspan : R.k ≤ R.h+8) {T : Finset α} (hT : T∈F) (ht : T.card=3) :
    23 ≤ ∑ A∈actualResidualV25 F, actualChargeV50 F T A := by
  have hall := actual_fibre_bound_v50 R hspan hT ht
  dsimp only at hall
  have hc := actual_residual_card_v25 R
  have hf := R.size
  have hs : (∑ x∈T, freq (actualResidualV25 F) x) ≤ ∑ _x∈T,(21:ℕ) := by
    apply Finset.sum_le_sum
    intro x hx
    have := root_residual_column_cap_v25 R hspan (crown_member_ground hT hx)
    omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,ht] at hs
  omega

theorem actual_double_count_65_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=32) (hspan : R.k ≤ R.h+8) :
    let G := (F.erase ∅) \ actualCrownV23 F
    let a := (crownTriplesV22 G).card
    46*a ≤ max 16 (a+6) * (∑ A∈G, (A.card-5)) := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let C := crownTriplesV22 G
  have hg : actualResidualV25 F ⊆ F := Finset.sdiff_subset
  have hs : C ⊆ crownTriplesV22 F := by
    intro T ht
    obtain ⟨hm,h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,h3⟩
  have hh := actual_charge_sum_v50 R hn hspan hs hg (m:=23)
    (fun T ht=>actual_charge_row_65_v50 R hn hk hspan (Finset.mem_filter.mp (hs ht)).1
      (Finset.mem_filter.mp (hs ht)).2)
  have heg : G=(actualResidualV25 F).erase ∅ := by
    ext A
    simp [G,actualResidualV25,and_assoc,and_left_comm,and_comm]
  have he : (∑ A∈actualResidualV25 F,(A.card-5)) = ∑ A∈G,(A.card-5) := by
    rw [heg]
    by_cases h0 : (∅ : Finset α)∈actualResidualV25 F
    · simpa using (Finset.sum_erase_add _ (fun A : Finset α=>A.card-5) h0).symm
    · rw [Finset.erase_eq_of_not_mem h0]
  rw [he] at hh
  change 46*C.card ≤ max 16 (C.card+6)*(∑ A∈G, (A.card-5))
  omega

theorem actual_65_arith_v50 (a b N E : ℕ)
    (hs : a+b+N=52) (he : E≤a+19) (hle : N≤E)
    (ht : a^2≤a+2*b+10*N) (hq : b^2≤47*E+b)
    (hc : 46*a≤max 16 (a+6)*(E-N)) : False := by
  by_cases h : a≤10
  · rw [max_eq_left (by omega)] at hc
    have := integer_tangent_v49 b 36
    omega
  rw [max_eq_right (by omega)] at hc
  have h3 := integer_tangent_v49 a 11
  have h4 : E-N≤26 := by omega
  have := hc.trans (Nat.mul_le_mul_left _ h4)
  omega

theorem root_eleven_65_v50 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=32) : R.h ≤ 23 := by
  by_contra! h
  have hspan : R.k ≤ R.h+8 := by omega
  have h5 : R.h+5 ≤ R.k := by
    by_contra! he
    have := (ordinary_tight_v50 R (by omega)).2 hn
    omega
  have hc := actual_double_count_65_v50 R hn hk hspan
  let B := actualCrownV23 F
  let G := (F.erase ∅) \ B
  have h9 : ∀ A∈B, 9≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with he|hm
    · rw [he,hn]; omega
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
    have hm := (root_missing_rank_v23 R hspan v).2
    have hd := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hv)
    unfold absenceV23
    omega
  have hb : B ⊆ F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R hA⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : B.card = 12 := by rw [show B.card=_ from root_actual_crown_card_v23 R,hn]
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  obtain ⟨hq,_⟩ := root_quad_cut_v49 R B hb h9
  have hi := min_loss_v50 R
  have hm := matching_loss_v50 R hspan
  rw [hn,hk] at hi hm
  change 5*11^2 + crownRankSum F ≤ 11*32+5*crownRankSum B at hm
  have hd : (∑ A∈G,(A.card-5)) =
      (∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
    have hh : (∑ A∈G, ((A.card-5) + (if 5≤A.card then 1 else 0))) =
        ∑ A∈G,(A.card-4) := by
      apply Finset.sum_congr rfl
      intro A _
      split <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at hh
    omega
  change 46*(crownTriplesV22 G).card ≤
    max 16 ((crownTriplesV22 G).card+6)*(∑ A∈G,(A.card-5)) at hc
  rw [hd] at hc
  exact actual_65_arith_v50 _ _ _ _ (by omega) (by omega) hle ht hq hc

#print axioms root_eleven_65_v50
end Frankl78
