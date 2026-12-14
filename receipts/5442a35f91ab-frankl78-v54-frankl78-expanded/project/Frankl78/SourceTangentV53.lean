import Frankl78.Thirteen75V51

/-! Keeping the exact source loss in the incidence tangent.
At a source the local tangent for a square shifts down by five. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem source_tangent_point_v53 (d i : ℕ) :
    2*((2*i+1)*d) + (20*i-40) ≤ 2*(i*(i+1))+2*d^2+20*d := by
  by_cases hi : 5≤i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show 20*(5+j)-40=60+20*j by omega]
    nlinarith [discrete_square_v51 d j]
  · have := discrete_square_v51 d i
    interval_cases i <;> omega

theorem source_tangent_v53 (R : Root F) (hspan : R.k≤R.h+8)
    {C : Family α} {r M Z W : ℕ} (hs : ∀ T∈C,T∈F ∧ T.card=r)
    (hM : R.k-(activeGround F).card≤M)
    {v : Finset α → Finset α → ℕ}
    (hrow : ∀ T∈C,Z+2*(∑ A∈C,(A∩T).card) ≤
      5*(∑ x∈T,freq (actualResidualV25 F) x)+W+(∑ A∈actualResidualV25 F,v T A))
    (i : ℕ) :
    Z*C.card+2*(2*i+1)*r*C.card+(20*i-40)*(crownPairsActualV24 F).card ≤
      (5*(r*M)+W)*C.card+2*(activeGround F).card*(i*(i+1))+
      (∑ A∈actualResidualV25 F,∑ T∈C,v T A) := by
  let U := activeGround F
  let S := crownSourcesV25 F
  let H := actualResidualV25 F
  have hS : S⊆U := fun _ hx=>(mem_crown_source_v25.mp hx).1
  have hsub : ∀ T∈C,T⊆U := fun _ ht=>crown_member_ground (hs _ ht).1
  have hsquare : ∀ x∈U,2*((2*i+1)*freq C x)+(if x∈S then 20*i-40 else 0) ≤
      2*(i*(i+1))+2*(freq C x)^2+5*(freq C x*(if x∈S then 4 else 0)) := by
    intro x _
    by_cases h : x∈S
    · simp only [if_pos h]; have := source_tangent_point_v53 (freq C x) i; omega
    · simp only [if_neg h]; have := discrete_square_v51 (freq C x) i; omega
  have hq := Finset.sum_le_sum hsquare
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    nsmul_eq_mul,Nat.cast_id,crown_sum_indicator_v25 hS,root_link_count_v25 R hspan,
    ←pair_intersection_sum_v51 hsub,←crown_incidence_identity hsub] at hq
  have heq : (∑ T∈C,∑ x∈T,(if x∈S then 4 else 0 : ℕ))=
      ∑ x∈U,freq C x*(if x∈S then 4 else 0) := by
    calc
      _ = ∑ T∈C,∑ x∈U,(if x∈T then (if x∈S then 4 else 0 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro T ht
        have he : U.filter (fun x=>x∈T) = T := by
          ext x;rw [Finset.mem_filter]
          exact ⟨And.right,fun h=>⟨hsub T ht h,h⟩⟩
        symm; rw [←Finset.sum_filter,he]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
        rfl
  have hcap : ∀ T∈C,Z+2*(∑ A∈C,(A∩T).card)+5*(∑ x∈T,(if x∈S then 4 else 0)) ≤
      (5*(r*M)+W)+(∑ A∈H,v T A) := by
    intro T ht
    have h : (∑ x∈T,(freq H x+(if x∈S then 4 else 0))) ≤ ∑ _x∈T,M :=
      Finset.sum_le_sum (fun x hx=>(root_residual_column_cap_v25 R hspan (hsub T ht hx)).trans hM)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,(hs T ht).2] at h
    have := hrow T ht
    unfold H at h ⊢
    omega
  have hw := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,
    ←Finset.mul_sum,←Finset.mul_sum,heq,Finset.sum_comm (s:=C) (t:=H),
    Nat.mul_comm C.card Z,Nat.mul_comm C.card (5*(r*M)+W)] at hw
  have hc : crownRankSum C=C.card*r := Finset.sum_const_nat (fun _ h => (hs _ h).2)
  rw [hc,Nat.mul_comm C.card,←Nat.mul_assoc (2*i+1),←Nat.mul_assoc 2,←Nat.mul_assoc 2,
    Nat.mul_left_comm U.card 2,←Nat.mul_assoc 2 U.card] at hq
  dsimp only [H,U] at hw hq
  omega
#print axioms source_tangent_v53

theorem source_quad_v53 (R : Root F) (hspan : R.k≤R.h+8) (hn : 13≤(activeGround F).card)
    {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4) (i : ℕ) :
    let H := actualResidualV25 F
    8*H.card*C.card+2*(2*i+1)*4*C.card+(20*i-40)*(crownPairsActualV24 F).card ≤
      (5*(4*(R.k-(activeGround F).card))+(5*(crownTriplesV22 (actualResidualV25 F)).card+4))*C.card+
      2*(activeGround F).card*(i*(i+1))+
      (∑ A∈H,∑ T∈C,quadCutV51 (actualCrownV23 F) T A) := by
  let G := actualResidualV25 F
  let B := actualCrownV23 F
  have hcut : ∀ A∈B,9≤A.card := by
    intro A h
    have := crown_row_size_v30 R hspan h
    omega
  have hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B :=
    fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he
  have hrow : ∀ T∈C,8*G.card+2*(∑ A∈C,(A∩T).card) ≤
      5*(∑ x∈T,freq G x)+(5*(crownTriplesV22 (actualResidualV25 F)).card+4)+(∑ A∈G,quadCutV51 B T A) := by
    intro T hT
    obtain ⟨hf,h4⟩ := hs T hT
    have hbase := quad_double_fibre_v51 R hcut hup hf h4
    dsimp only at hbase
    have hw : 2*(∑ A∈C,(A∩T).card) ≤ ∑ A∈G, (if A.card=4 then 2*(A∩T).card else 0) := by
      rw [←Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A ha
        obtain ⟨hfa,he⟩ := hs A ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfa,fun hb=>by have := hcut A hb; omega⟩,he⟩
      · exact fun _ _ _=> Nat.zero_le _
    dsimp only [G,B,actualResidualV25] at hw hbase ⊢
    omega
  exact source_tangent_v53 R hspan hs le_rfl hrow i
#print axioms source_quad_v53

theorem source_pent_v53 (R : Root F) (hspan : R.k≤R.h+8) (hn : 13≤(activeGround F).card)
    {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=5) (i : ℕ) :
    let H := actualResidualV25 F
    9*H.card*C.card+2*(2*i+1)*5*C.card+(20*i-40)*(crownPairsActualV24 F).card ≤
      (5*(5*(R.k-(activeGround F).card))+(4*(pentSmallV51 (actualResidualV25 F)).card+3))*C.card+
      2*(activeGround F).card*(i*(i+1))+
      (∑ A∈H,∑ T∈C,pentCutV51 (actualCrownV23 F) T A) := by
  let G := actualResidualV25 F
  let B := actualCrownV23 F
  have hcut : ∀ A∈B,11≤A.card := by
    intro A h
    have := crown_row_size_v30 R hspan h
    omega
  have hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B :=
    fun _ ha _ hd he=>actual_crown_upward_v50 R hspan ha hd he
  have hrow : ∀ T∈C,9*G.card+2*(∑ A∈C,(A∩T).card) ≤
      5*(∑ x∈T,freq G x)+(4*(pentSmallV51 (actualResidualV25 F)).card+3)+(∑ A∈G,pentCutV51 B T A) := by
    intro T hT
    obtain ⟨hf,h4⟩ := hs T hT
    have hbase := pent_double_fibre_v51 R hcut hup hf h4
    dsimp only at hbase
    have hw : 2*(∑ A∈C,(A∩T).card) ≤ ∑ A∈G, (if A.card=5 then 2*(A∩T).card else 0) := by
      rw [←Finset.sum_filter,Finset.mul_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro A ha
        obtain ⟨hfa,he⟩ := hs A ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hfa,fun hb=>by have := hcut A hb; omega⟩,he⟩
      · exact fun _ _ _=> Nat.zero_le _
    dsimp only [G,B,actualResidualV25] at hw hbase ⊢
    omega
  exact source_tangent_v53 R hspan hs le_rfl hrow i
#print axioms source_pent_v53
end Frankl78
