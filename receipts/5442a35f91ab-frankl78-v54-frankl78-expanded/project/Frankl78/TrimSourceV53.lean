import Frankl78.SourceTangentV53
import Frankl78.TwelveTrimColumnsV53

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

theorem cut_source_tangent_v53 {B : Family α}
    {C : Family α} {r M Z W : ℕ} (hs : ∀ T∈C,T∈F ∧ T.card=r)
    (hM : ∀ x∈activeGround F, freq (F \ B) x + (if x∈crownSourcesV25 F then 4 else 0) ≤ M)
    {v : Finset α → Finset α → ℕ}
    (hrow : ∀ T∈C,Z+2*(∑ A∈C,(A∩T).card) ≤
      5*(∑ x∈T,freq ((F \ B)) x)+W+(∑ A∈(F \ B),v T A))
    (i : ℕ) :
    Z*C.card+2*(2*i+1)*r*C.card+(20*i-40)*(crownSourcesV25 F).card ≤
      (5*(r*M)+W)*C.card+2*(activeGround F).card*(i*(i+1))+
      (∑ A∈(F \ B),∑ T∈C,v T A) := by
  let U := activeGround F
  let S := crownSourcesV25 F
  let H := (F \ B)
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
    nsmul_eq_mul,Nat.cast_id,crown_sum_indicator_v25 hS,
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
      Finset.sum_le_sum (fun x hx=>hM x (hsub T ht hx))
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
  dsimp only [H,U,S] at hw hq
  omega
#print axioms cut_source_tangent_v53

theorem cut_source_quad_v53 {B : Family α} (R : Root F)
    (hcut : ∀ A∈B,9≤A.card) (hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B)
    {M : ℕ} (hM : ∀ x∈activeGround F, freq (F \ B) x + (if x∈crownSourcesV25 F then 4 else 0) ≤ M)
    {C : Family α} (hs : ∀ T∈C,T∈F ∧ T.card=4) (i : ℕ) :
    let H := (F \ B)
    8*H.card*C.card+2*(2*i+1)*4*C.card+(20*i-40)*(crownSourcesV25 F).card ≤
      (5*(4*M)+(5*(crownTriplesV22 ((F \ B))).card+4))*C.card+
      2*(activeGround F).card*(i*(i+1))+
      (∑ A∈H,∑ T∈C,quadCutV51 B T A) := by
  let G := (F \ B)
  have hrow : ∀ T∈C,8*G.card+2*(∑ A∈C,(A∩T).card) ≤
      5*(∑ x∈T,freq G x)+(5*(crownTriplesV22 ((F \ B))).card+4)+(∑ A∈G,quadCutV51 B T A) := by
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
    dsimp only [G] at hw hbase ⊢
    omega
  exact cut_source_tangent_v53 hs hM hrow i
#print axioms cut_source_quad_v53

end Frankl78
