import Frankl78.ThirteenSharedV51

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2200000
theorem six_quad_thirteen_v51 (R : Root F) (hn : (activeGround F).card=13)
    (hspan : R.k ≤ R.h+8) {C : Family α}
    (hs : ∀ T∈C,T∈F ∧ T.card=4) {M : ℕ} (h20 : 20≤M)
    (hhi : 3*C.card+5≤3*M) (hlo : 40+24*(crownPairsActualV24 F).card≤2*M)
    (A : Finset α) (hA : A∈F) :
    (∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ M*(A.card-6) := by
  let B := actualCrownV23 F
  have h11 : ∀ T, A∪T∈B → 11≤(A∪T).card := by
    intro T h
    have := crown_row_size_v30 R hspan h
    omega
  by_cases hl : A.card≤6
  · have he : (∑ T∈C,quadCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have hnot : A ∪ T ∉ B := fun h=>by have := h11 T h; omega
      simp [quadCutV51,hnot]
    exact he.le.trans (Nat.zero_le _)
  have hp := thirteen_pair_limit_v51 hn hs A
  by_cases h7 : A.card=7
  · rw [h7] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=11 )).card ≤ (crownPairsActualV24 F).card*1 at hp
    have h : (∑ T∈C, quadCutV51 B T A) ≤
        ∑ T∈C, (if A∪T∈B ∧ (A∪T).card=11 then 8 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      by_cases hm : A∪T∈B
      · have := h11 T hm
        simp only [quadCutV51,hm,show (A∪T).card=11 by omega, true_and, if_true]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    rw [h7,show (7:ℕ)-6=1 from rfl]
    omega
  clear hp
  have hp := thirteen_pair_limit_v51 hn hs A
  by_cases h8 : A.card=8
  · rw [h8] at hp
    change (C.filter (fun T=>A∪T∈B ∧ (A∪T).card=11)).card ≤ (crownPairsActualV24 F).card * 8 at hp
    let D := activeGround F \ A
    have hd : D.card + A.card = 13 :=
      (Finset.card_sdiff_add_card_eq_card (crown_member_ground hA)).trans hn
    have hsub : C.filter (fun T=>Disjoint A T) ⊆ D.powersetCard 4 := by
      intro T ht
      obtain ⟨hm,hdis⟩ := Finset.mem_filter.mp ht
      obtain ⟨hf,h4⟩ := hs T hm
      exact Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_sdiff.mpr
        ⟨crown_member_ground hf h,fun ha=>Finset.disjoint_left.mp hdis ha h⟩,h4⟩
    have hcap := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,show D.card=5 by omega] at hcap
    change _ ≤ 5 at hcap
    have h : (∑ T∈C, quadCutV51 B T A) ≤ ∑ T∈C,
        (8*(if Disjoint A T then 1 else 0) +
         3*(if A∪T∈B ∧ (A∪T).card=11 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_add_card_inter A T
      have he : Disjoint A T ↔ (A∩T).card=0 :=
        Finset.disjoint_iff_inter_eq_empty.trans Finset.card_eq_zero.symm
      by_cases hm : A∪T∈B
      · simp only [quadCutV51,hm,true_and,he]
        split_ifs <;> omega
      · simp [quadCutV51,hm]
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_boole,
      Finset.sum_boole,Nat.cast_id,Nat.cast_id] at h
    change (∑ T∈C,quadCutV51 B T A) ≤ _
    rw [h8,show (8:ℕ)-6=2 from rfl]
    omega
  have hi := sparse_cost_v51 (v:=quadCutV51) (B:=B) (w:=3) (K:=4) hs (fun _ _=>rfl) A hA (by omega)
  change _ ≤ 3*C.card+5 at hi
  exact hi.trans (hhi.trans (by rw [Nat.mul_comm 3];exact Nat.mul_le_mul_left M (by omega)))

theorem six_quad_tangent_v51 (R : Root F) (hn : 11≤(activeGround F).card) (hnk : (activeGround F).card≤R.k)
    (hspan : R.k≤R.h+8) {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4)
    {p M L J : ℕ} (hL : L+4+4*R.k≤12*(activeGround F).card+J)
    (hA : ∀ A∈F,p*(∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤ M*(A.card-6))
    (i : ℕ) :
    let G := (F.erase ∅) \ actualCrownV23 F
    let a := (crownTriplesV22 G).card
    p*(L*C.card+2*(2*i+1)*4*C.card) ≤
      p*((J+5*a)*C.card+2*(activeGround F).card*(i*(i+1)))+
      M*(∑ A∈actualResidualV25 F,(A.card-6)) := by
  let G := (F.erase ∅) \ actualCrownV23 F
  let H := actualResidualV25 F
  have h9 : ∀ A∈actualCrownV23 F, 9≤A.card := by
    intro A h
    have := crown_row_size_v30 R hspan h
    omega
  have hf : ∀ x∈activeGround F, freq H x ≤ R.k-(activeGround F).card := by
    intro x hx
    have := root_residual_column_cap_v25 R hspan hx
    unfold H
    omega
  have hw := quad_double_sum_v51 R h9
    (fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he) hs hf i
  have ht : crownTriplesV22 H=crownTriplesV22 G := by
    ext T
    by_cases h : T=∅ <;> simp [G,H,actualResidualV25,crownTriplesV22,h]
  have hq : p*(∑ A∈H,∑ T∈C,quadCutV51 (actualCrownV23 F) T A) ≤
      M*(∑ A∈H,(A.card-6)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun A ha=>hA A (Finset.mem_sdiff.mp ha).1
  have hc := actual_residual_card_v25 R
  have hsize := R.size
  have hl : (L+(20*(R.k-(activeGround F).card)+5*(crownTriplesV22 G).card+4))*C.card ≤
      (8*H.card + (J+5*(crownTriplesV22 G).card))*C.card :=
    Nat.mul_le_mul_right _ (by unfold H; omega)
  change 8*H.card*C.card+2*(2*i+1)*4*C.card ≤
    (20*(R.k-(activeGround F).card)+5*(crownTriplesV22 H).card+4)*C.card+_+_ at hw
  rw [ht] at hw
  rw [Nat.add_mul L,Nat.add_mul (8*H.card)] at hl
  have hh : L*C.card+2*(2*i+1)*4*C.card ≤
      ((J+5*(crownTriplesV22 G).card)*C.card+2*(activeGround F).card*(i*(i+1)))+
      (∑ A∈H,∑ T∈C,quadCutV51 (actualCrownV23 F) T A) := by
    dsimp only [H,actualResidualV25] at hw hl ⊢
    omega
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [Nat.mul_add p _ (∑ _A∈H,_)]
  exact Nat.add_le_add_left hq _

theorem thirteen_pent_count_v51 (b N E S P : ℕ)
    (hs : b+N=60) (he : E+4*S≤72) (hd : E≤N+22) (hP : 2*N≤E+P)
    (hcase : (S=0 ∧ b≤10) ∨ (S=1 ∧ b≤12) ∨ (S=2 ∧ b≤13) ∨ (S=3 ∧ b≤10))
    (hq : ∀ M : ℕ, 20≤M → 3*b+5≤3*M → 40+24*S≤2*M →
      ∀ i : ℕ, 1*(4*b+2*(2*i+1)*4*b) ≤
      1*((0+5*0)*b+2*13*(i*(i+1)))+M*(E+P-2*N)) : 41≤P := by
  rcases hcase with h|h|h|h
  · have hq2 := hq 20 (by omega) (by omega) (by omega) 2
    have hq3 := hq 20 (by omega) (by omega) (by omega) 3
    omega
  · have hq2 := hq 32 (by omega) (by omega) (by omega) 2
    have hq3 := hq 32 (by omega) (by omega) (by omega) 3
    have hq4 := hq 32 (by omega) (by omega) (by omega) 4
    omega
  · have hq4 := hq 44 (by omega) (by omega) (by omega) 4
    omega
  · have hq3 := hq 56 (by omega) (by omega) (by omega) 3
    omega

#print axioms six_quad_thirteen_v51
#print axioms thirteen_pent_count_v51
end Frankl78
