import RieszOrder8Mask

/-! §7. For A,B in the powerset the exponent is the number of
coordinates in their symmetric difference. At degree one there is
one new coordinate i and the other coordinates are entirely free. -/
noncomputable section
namespace Trinomial.LabelSupport
open Finset
open scoped ComplexConjugate Classical
variable {I G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]
  {g : I → G} {x : I → ℂ} {w : ℝ} {S : Finset I}

lemma mask_position (hg : Function.Injective g) (i : I) {A B : Finset I}
    (ha : A ⊆ S) (hb : B ⊆ S) :
    (deltaSize S A B = 1 ∧ generator g i + (∑ k ∈ B, generator g k) =
      ∑ k ∈ A, generator g k) ↔ i ∉ B ∧ A = insert i B := by
  rw [deltaSize,inter_eq_right.mpr (sdiff_subset.trans ha),
    inter_eq_right.mpr (sdiff_subset.trans hb)]
  constructor
  · rintro ⟨hs,he⟩
    obtain ⟨D,hD⟩ := degree_map g
    have hc := congrArg D he
    simp only [map_add,map_sum,hD,sum_const,nsmul_eq_mul,mul_one] at hc
    have hu := card_sdiff_add_card_inter A B
    have hv := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hv
    have hsub : B ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
    have hA : A = insert j B := by
      rw [← sdiff_union_of_subset hsub,hj,singleton_union]
    have hjb : j ∉ B := (mem_sdiff.mp (show j ∈ A \ B by simp [hj])).2
    rw [hA,sum_insert hjb] at he
    have hij := generator_inj hg (add_right_cancel he)
    rw [hij]
    exact ⟨hjb,hA⟩
  · rintro ⟨hi,rfl⟩
    have ht : insert i B \ B = {i} := by
      ext k
      simp only [mem_sdiff,mem_insert,mem_singleton]
      grind
    simp [ht,sum_insert hi]

lemma mask_term (hg : Function.Injective g) (x u : I → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (i : I) {A B : Finset I} (ha : A ⊆ S) (hb : B ⊆ S) :
    (if deltaSize S A B = 1 then atom (generator g) x u i A B else 0) =
      if i ∉ B ∧ A = insert i B then x i * conj (u i) else 0 := by
  unfold atom
  simp only [← ite_and,mask_position hg i ha hb]
  split
  · rename_i h
    rw [h.2,prod_insert h.1,map_mul]
    calc
      _ = (x i * conj (u i)) * ((∏ j ∈ B, u j) * conj (∏ j ∈ B, u j)) := by ring
      _ = _ := by rw [Complex.mul_conj']; simp [norm_prod,hu]
  · rfl

omit [Fintype I] in
lemma count_at (i : I) (S : Finset I) (c : ℂ) :
    (∑ B ∈ S.powerset, ∑ A ∈ S.powerset,
      if i ∉ B ∧ A = insert i B then c else 0) =
    if i ∈ S then (2:ℂ)^S.card / 2 * c else 0 := by
  have he : (∑ B ∈ S.powerset, ∑ A ∈ S.powerset,
      if i ∉ B ∧ A = insert i B then c else 0) =
      ∑ B ∈ S.powerset, if i ∉ B ∧ i ∈ S then c else 0 := by
    apply sum_congr rfl
    intro B hB
    by_cases h : i ∈ B
    · simp [h]
    · simp [h,mem_powerset,insert_subset_iff,mem_powerset.mp hB]
  rw [he]
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    simp only [hi,and_true]
    have hd : S.powerset = (insert i (S.erase i)).powerset := by rw [insert_erase hi]
    rw [hd,sum_powerset_insert (notMem_erase i S)]
    have hz : (∑ B ∈ (S.erase i).powerset, if i ∉ B then c else 0) =
        ∑ _B ∈ (S.erase i).powerset, c := by
      apply sum_congr rfl
      intro B hB
      exact if_pos (fun h => notMem_erase i S (mem_powerset.mp hB h))
    rw [hz,← card_erase_add_one hi]
    simp [card_powerset,pow_succ]
  · simp [hi]

lemma mask_coefficient (hg : Function.Injective g) (x u : I → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (S : Finset I) :
    (∑ A ∈ S.powerset, ∑ B ∈ S.powerset, ∑ i,
      if deltaSize S A B = 1 then atom (generator g) x u i A B else 0) =
    (2:ℂ)^S.card / 2 * linearPart g x u S := by
  have e (i : I) :
      (∑ B ∈ S.powerset, ∑ A ∈ S.powerset,
        if deltaSize S A B = 1 then atom (generator g) x u i A B else 0) =
      if i ∈ S then (2:ℂ)^S.card / 2 * (x i * conj (u i)) else 0 := by
    rw [← count_at]
    apply sum_congr rfl
    intro B hb
    apply sum_congr rfl
    intro A ha
    exact mask_term hg x u hu i (mem_powerset.mp ha) (mem_powerset.mp hb)
  rw [reverse_triple]
  simp only [e]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,linear_part_formula hg]

#print axioms mask_coefficient

lemma deriv_monomial_zero (c : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => c * z^n) (if n=1 then c else 0) 0 := by
  have h := (hasDerivAt_pow n (0:ℂ)).const_mul c
  cases n with
  | zero => simpa using h
  | succ n => cases n <;> simpa using h

lemma differentiable_mask (g : I → G) (x u : I → ℂ) (S : Finset I) :
    Differentiable ℂ (mask g x u S S) := by
  unfold mask
  apply Differentiable.fun_sum
  intro A _
  apply Differentiable.fun_sum
  intro B _
  apply Differentiable.fun_sum
  intro i _
  exact (differentiable_const _).mul (differentiable_id.pow _)

lemma mask_deriv (hg : Function.Injective g) (x u : I → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (S : Finset I) :
    HasDerivAt (mask (generator g) x u S S) ((2:ℂ)^S.card / 2 * linearPart g x u S) 0 := by
  rw [← mask_coefficient hg x u hu S]
  unfold mask
  apply HasDerivAt.fun_sum
  intro A _
  apply HasDerivAt.fun_sum
  intro B _
  apply HasDerivAt.fun_sum
  intro i _
  exact deriv_monomial_zero _ _

#print axioms mask_deriv
end Trinomial.LabelSupport

