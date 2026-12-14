import Frankl78.PentQuadTraceV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem pq_cross_v53 {U : Finset α} {C D : Family α} (hs : ∀ T∈C,T⊆U) :
    (∑ T∈C,∑ A∈D,(A∩T).card)=∑ x∈U,freq C x*freq D x := by
  simp only [trace_incidence_v50]
  calc
    _ = ∑ T∈C,∑ x∈U, (if x∈T then freq D x else 0) := by
      apply Finset.sum_congr rfl
      intro T hT
      have he : U.filter (fun x => x∈T) = T := by
        ext x
        rw [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨hs T hT h,h⟩⟩
      rw [←Finset.sum_filter,he]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      rfl

theorem pq_tangent_v53 {U : Finset α} {C D : Family α}
    (hc : ∀ T∈C,T⊆U ∧ T.card=5) (hd : ∀ T∈D,T⊆U ∧ T.card=4) (i : ℕ) :
    2*(2*i+1)*(10*C.card+4*D.card) ≤ 2*U.card*(i*(i+1))+
      8*(∑ T∈C,∑ A∈C,(A∩T).card)+8*(∑ T∈C,∑ A∈D,(A∩T).card)+
      2*(∑ T∈D,∑ A∈D,(A∩T).card) := by
  have hC : ∀ T∈C,T⊆U := fun _ h=>(hc _ h).1
  have hD : ∀ T∈D,T⊆U := fun _ h=>(hd _ h).1
  have hl : ∀ x∈U,2*(2*i+1)*(2*freq C x+freq D x) ≤
      2*(i*(i+1))+8*(freq C x)^2+8*(freq C x*freq D x)+2*(freq D x)^2 := by
    intro x _
    have h := Nat.mul_le_mul_left 2 (discrete_square_v51 (2*freq C x+freq D x) i)
    rw [←Nat.mul_assoc] at h
    apply h.trans
    nlinarith
  have h := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,Finset.sum_add_distrib,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    ←pair_intersection_sum_v51 hC,←pq_cross_v53 hC,←pair_intersection_sum_v51 hD,
    ←crown_incidence_identity hC,←crown_incidence_identity hD] at h
  have h5 : crownRankSum C=C.card*5 := Finset.sum_const_nat (fun _ h=>(hc _ h).2)
  have h4 : crownRankSum D=D.card*4 := Finset.sum_const_nat (fun _ h=>(hd _ h).2)
  rw [h5,h4,Nat.mul_left_comm U.card 2,←Nat.mul_assoc 2 U.card,
    show 2*(C.card*5)+D.card*4=10*C.card+4*D.card by omega] at h
  exact h

theorem pq_estimate_v53 (R : Root F) (hspan : R.k≤R.h+8) (hn : (activeGround F).card=14)
    (hk : R.k=37 ∨ R.k=38) {C D : Family α} (hc : ∀ T∈C,T∈F ∧ T.card=5)
    (hd : ∀ T∈D,T∈F ∧ T.card=4)
    (ha : (crownTriplesV22 (actualResidualV25 F)).card=0)
    (hb : (pentSmallV51 (actualResidualV25 F)).card≤D.card) (i : ℕ) :
    let H := actualResidualV25 F
    let B := actualCrownV23 F
    2*(2*i+1)*(10*C.card+4*D.card)+12*D.card ≤
      28*(i*(i+1))+4*((45+4*D.card)*C.card)+
      4*(∑ A∈H,∑ T∈C,pentCutV51 B T A)+(∑ A∈H,∑ T∈D,quadCutV51 B T A) := by
  intro H B
  have hcard : H.card+14=2*R.k := by
    have := actual_residual_card_v25 R
    have := R.size
    unfold H
    omega
  have hcut : ∀ A∈B,11≤A.card := by
    intro A h
    have := crown_row_size_v30 R hspan h
    omega
  have hup : ∀ A∈B,∀ X∈F,A⊆X → X∈B :=
    fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he
  have hcap : ∀ T∈F,(∑ x∈T,freq H x) ≤ T.card*(R.k-14) := by
    intro T ht
    have h : (∑ x∈T,freq H x) ≤ ∑ _x∈T,(R.k-14) := by
      apply Finset.sum_le_sum
      intro x hx
      have := root_residual_column_cap_v25 R hspan (crown_member_ground ht hx)
      unfold H
      omega
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h
  have hP : ∀ T∈C,2*(∑ A∈C,(A∩T).card)+2*(∑ A∈D,(A∩T).card) ≤
      (45+4*D.card)+(∑ A∈H,pentCutV51 B T A) := by
    intro T ht
    obtain ⟨hf,h5⟩ := hc T ht
    have hp := pent_quad_fibre_v53 R hcut hup hf h5
    have h := hcap T hf
    rw [h5] at h
    have hw : 2*(∑ A∈C,(A∩T).card)+2*(∑ A∈D,(A∩T).card) ≤
        ∑ A∈H,(if A.card=5 ∨ A.card=4 then 2*(A∩T).card else 0) := by
      have hdis : Disjoint C D := Finset.disjoint_left.mpr (fun a h1 h2=>by
        have := (hc a h1).2
        have := (hd a h2).2
        omega)
      rw [←Finset.sum_filter,Finset.mul_sum,Finset.mul_sum,←Finset.sum_union hdis]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A ha
        rcases Finset.mem_union.mp ha with h|h
        · obtain ⟨hm,h5⟩ := hc A h
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,fun hh=>by have := hcut _ hh;omega⟩,Or.inl h5⟩
        obtain ⟨hm,h4⟩ := hd A h
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,fun hh=>by have := hcut _ hh;omega⟩,Or.inr h4⟩
      · exact fun _ _ _=>Nat.zero_le _
    dsimp only [H,B,actualResidualV25] at hcard hb h hp hw ⊢
    omega
  have hQ : ∀ T∈D,12+2*(∑ A∈D,(A∩T).card)≤(∑ A∈H,quadCutV51 B T A) := by
    intro T ht
    obtain ⟨hf,h4⟩ := hd T ht
    have hq := quad_double_fibre_v51 R (B:=B) (fun A h=>by have := hcut A h;omega) hup hf h4
    have h := hcap T hf
    rw [h4] at h
    have hw : 2*(∑ A∈D,(A∩T).card) ≤
        ∑ A∈H,(if A.card=4 then 2*(A∩T).card else 0) := by
      rw [←Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A ha
        obtain ⟨hm,h4⟩ := hd A ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hm,fun hh=>by have := hcut _ hh;omega⟩,h4⟩
      · exact fun _ _ _=>Nat.zero_le _
    dsimp only [H,B,actualResidualV25] at hcard ha h hq hw ⊢
    omega
  have hp := Finset.sum_le_sum hP
  have hq := Finset.sum_le_sum hQ
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_comm (s:=C) (t:=H),Nat.mul_comm C.card (45+4*D.card)] at hp
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    ←Finset.mul_sum,Finset.sum_comm (s:=D) (t:=H)] at hq
  have hl := pq_tangent_v53 (U:=activeGround F) (C:=C) (D:=D)
    (fun _ h=>⟨crown_member_ground (hc _ h).1,(hc _ h).2⟩)
    (fun _ h=>⟨crown_member_ground (hd _ h).1,(hd _ h).2⟩) i
  rw [hn] at hl
  omega
#print axioms pq_estimate_v53
end Frankl78
