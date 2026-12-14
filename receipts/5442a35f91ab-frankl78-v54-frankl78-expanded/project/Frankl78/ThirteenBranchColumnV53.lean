import Frankl78.ThirteenSparseV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2800000

theorem thirteen_short_branch_v53 {B C : Family α} {r k : ℕ}
    (hB : ∀ A∈B,11≤A.card) (hr : (B.filter (fun A=>A.card=11)).card≤r)
    (hs : ∀ T∈C,T.card=k) (A : Finset α) (hA : A.card+k≤11) :
    (C.filter (fun T=>A∪T∈B)).card≤r := by
  apply le_trans _ hr
  apply Finset.card_le_card_of_injOn (fun T=>A∪T)
  · intro T ht
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp ht
    have := Finset.card_union_le A T
    have := hs T h
    have := hB _ h'
    exact Finset.mem_filter.mpr ⟨h',by omega⟩
  have hd : ∀ T∈C.filter (fun T=>A∪T∈B),Disjoint A T := by
    intro T ht
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp ht
    have := Finset.card_union_add_card_inter A T
    have := hs T h
    have := hB _ h'
    rw [Finset.disjoint_iff_inter_eq_empty,←Finset.card_eq_zero]
    omega
  intro T ht W hw he
  change A∪T=A∪W at he
  ext x
  by_cases hx : x∈A
  · have h1 := Finset.disjoint_left.mp (hd _ ht) hx
    have h2 := Finset.disjoint_left.mp (hd _ hw) hx
    simp [h1,h2]
  simpa [hx] using (show x∈A∪T ↔ x∈A∪W by rw [he])

theorem thirteen_trim_quad_column_v53 (_R : Root F) (hn : (activeGround F).card=13)
    {B C : Family α} {r : ℕ} (hB : ∀ A∈B,11≤A.card) (hr : (B.filter (fun A=>A.card=11)).card≤r)
    (hs : ∀ T∈C,T∈F ∧ T.card=4) (A : Finset α) (hA : A∈F) :
    3*(∑ T∈C,quadCutV51 B T A) ≤ max (12*r) (3*C.card+25)*(A.card-5) := by
  by_cases hl : A.card≤6
  · have hz : (∑ T∈C,quadCutV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h4 := (hs T ht).2
      have hu := Finset.card_union_le A T
      have he : A∪T∉B := fun h=>by have := hB _ h;omega
      simp [quadCutV51,he]
    rw [hz,mul_zero];omega
  by_cases hl' : A.card=7
  · have h := thirteen_short_branch_v53 hB hr (k:=4) (C:=C) (fun _ h=>(hs _ h).2) A (by omega)
    have hu : (∑ T∈C,quadCutV51 B T A)≤∑ T∈C,(if A∪T∈B then 8 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T _
      unfold quadCutV51
      by_cases hm : A∪T∈B <;> simp only [hm,true_and,if_true,false_and,if_false] <;> first | omega | (split_ifs <;> omega)
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hu
    rw [hl',show (7:ℕ)-5=2 from rfl];omega
  have hi := sparse_cost_v51 (v:=quadCutV51) (B:=B) (w:=3) (K:=5) hs (fun _ _=>rfl) A hA (by omega)
  change _ ≤ 3*C.card+25 at hi
  rw [Nat.mul_comm (max _ _)]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem thirteen_trim_triple_column_v53 (R : Root F) (hn : (activeGround F).card=13)
    {B C : Family α} {r : ℕ} (hB : ∀ A∈B,11≤A.card) (hr : (B.filter (fun A=>A.card=11)).card≤r)
    (hs : C⊆crownTriplesV22 F) (A : Finset α) (hA : A∈F) :
    12*(∑ T∈C,cutChargeV51 B T A) ≤ min (16*C.card) (max (16*r) (3*(C.card+6)))*(A.card-5) := by
  by_cases hl : A.card≤7
  · have hz : (∑ T∈C,cutChargeV51 B T A)=0 := by
      apply Finset.sum_eq_zero
      intro T ht
      have h3 := (Finset.mem_filter.mp (hs ht)).2
      have hu := Finset.card_union_le A T
      have he : A∪T∉B := fun h=>by have := hB _ h;omega
      simp [cutChargeV51,he]
    rw [hz,mul_zero];omega
  have h4 : (∑ T∈C,cutChargeV51 B T A)≤C.card*4 := by
    have h : (∑ T∈C,cutChargeV51 B T A)≤∑ _T∈C,(4:ℕ) := by
      apply Finset.sum_le_sum
      intro T _
      unfold cutChargeV51
      split_ifs <;> omega
    simpa using h
  by_cases hl' : A.card=8
  · have h := thirteen_short_branch_v53 hB hr (k:=3) (C:=C)
      (fun _ h=>(Finset.mem_filter.mp (hs h)).2) A (by omega)
    have hu : (∑ T∈C,cutChargeV51 B T A)≤∑ T∈C,(if A∪T∈B then 4 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro T _
      unfold cutChargeV51
      split_ifs <;> omega
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hu
    rw [hl',show (8:ℕ)-5=3 from rfl];omega
  have h2 := (disjoint_triple_count_v50 R hs A hA (by omega)).1
  have h : (∑ T∈C,cutChargeV51 B T A) ≤ ∑ T∈C, (1 + 3*(if Disjoint A T then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    unfold cutChargeV51
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at h
  rw [show (12:ℕ)=4*3 from rfl,Nat.mul_assoc,Nat.mul_comm (min _ _)]
  exact Nat.mul_le_mul (by omega) (by omega)
#print axioms thirteen_trim_triple_column_v53
#print axioms thirteen_trim_quad_column_v53
end Frankl78
