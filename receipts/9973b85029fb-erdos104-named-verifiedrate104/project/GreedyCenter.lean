import GreedyMoment

open scoped BigOperators RealInnerProductSpace

namespace Erdos104Greedy
open Finset
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def mean (W : Finset ι) (f : ι → H) : H :=
  (W.card : ℝ)⁻¹ • ∑ i ∈ W, f i

noncomputable def avgRow (W : Finset ι) (d : ι → ι → ℝ) (i : ι) :=
  (∑ j ∈ W, d i j)/(W.card : ℝ)

noncomputable def avgAll (W : Finset ι) (d : ι → ι → ℝ) :=
  (∑ i ∈ W, ∑ j ∈ W, d i j)/(W.card : ℝ)^2

theorem centered (W : Finset ι) (hW : 0 < W.card) (f : ι → H) (L : ι → ℝ)
    (i j : ι) :
    ⟪f i - mean W f, f j - mean W f⟫ =
      avgRow W (defect f L) i + avgRow W (defect f L) j -
      avgAll W (defect f L) - defect f L i j := by
  have hN : (W.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hW)
  let L0 := ∑ k ∈ W, L k
  let K (x y : ι) := ⟪f x, f y⟫
  have hr (x : ι) : (∑ y ∈ W, defect f L x y) =
      ((W.card : ℝ)*L x+L0)/2 - ∑ y ∈ W, K x y := by
    simp [defect, K, L0, ← sum_div, sum_add_distrib, sum_sub_distrib]
  have ha : (∑ x ∈ W, ∑ y ∈ W, defect f L x y) =
      (W.card : ℝ)*L0 - ∑ x ∈ W, ∑ y ∈ W, K x y := by
    simp only [hr, sum_sub_distrib]
    congr 1
    rw [← sum_div, sum_add_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul, L0]
    ring
  have hs : (∑ x ∈ W, ⟪f x, f j⟫) = ∑ x ∈ W, K j x := by
    exact sum_congr rfl (fun x _ => real_inner_comm _ _)
  rw [avgAll, ha]
  simp only [inner_sub_left, inner_sub_right, mean, real_inner_smul_left,
    real_inner_smul_right, sum_inner, inner_sum, avgRow, hr, hs, ← mul_sum]
  change K i j - (↑W.card)⁻¹ * (∑ x ∈ W, K j x) -
       ((↑W.card)⁻¹ * (∑ x ∈ W, K i x) -
          (↑W.card)⁻¹ * ((↑W.card)⁻¹ * ∑ x ∈ W, ∑ y ∈ W, K y x)) = _
  rw [sum_comm (s := W) (t := W) (f := fun x y => K y x)]
  unfold defect
  change _ = _ + _ - _ - ((L i + L j)/2 - K i j)
  field_simp [hN]
  ring

#print axioms centered
end Erdos104Greedy

namespace Erdos104Greedy
open Finset
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem small_rows (W : Finset ι) (hW : 0 < W.card) (f : ι → H) (L : ι → ℝ)
    {τ : ℝ}
    (ho : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → 0 ≤ defect f L i j) :
    ∃ V ⊆ W,
      τ * (W.card : ℝ) * ((W.card - V.card : ℕ) : ℝ) ≤
        ∑ i ∈ W, ∑ j ∈ W, |defect f L i j| ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j →
        ⟪f i - mean W f, f j - mean W f⟫ ≤
          2*τ + (∑ i ∈ W, ∑ j ∈ W, |defect f L i j|)/(W.card : ℝ)^2 := by
  classical
  have hN : 0 < (W.card : ℝ) := by exact_mod_cast hW
  let t (i : ι) := ∑ j ∈ W, |defect f L i j|
  let V := W.filter fun i => t i ≤ τ*(W.card : ℝ)
  have hsub : V ⊆ W := filter_subset _ _
  refine ⟨V,hsub,?_,?_⟩
  · rw [← card_sdiff_of_subset hsub]
    calc
      _ = ∑ _ ∈ W \ V, τ*(W.card : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i ∈ W \ V, t i := by
        apply sum_le_sum
        intro i hi
        have hm := mem_sdiff.mp hi
        have hh : ¬t i ≤ τ*(W.card:ℝ) := fun hk => hm.2 (mem_filter.mpr ⟨hm.1,hk⟩)
        exact (lt_of_not_ge hh).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ =>
        sum_nonneg fun _ _ => abs_nonneg _)
  · intro i hi j hj hij
    have hrow (a : ι) (ha : a ∈ V) : avgRow W (defect f L) a ≤ τ := by
      apply (div_le_iff₀ hN).mpr
      exact (sum_le_sum (fun k _ => le_abs_self (defect f L a k))).trans (mem_filter.mp ha).2
    have ha : -(avgAll W (defect f L)) ≤
        (∑ i ∈ W, ∑ j ∈ W, |defect f L i j|)/(W.card : ℝ)^2 := by
      rw [avgAll, ← neg_div, ← sum_neg_distrib]
      simp only [← sum_neg_distrib]
      exact div_le_div_of_nonneg_right
        (sum_le_sum (fun i _ => sum_le_sum (fun j _ => neg_le_abs (defect f L i j)))) (sq_nonneg _)
    rw [centered W hW f L i j]
    linarith only [hrow i hi,hrow j hj,ha,ho i (hsub hi) j (hsub hj) hij]

#print axioms small_rows
end Erdos104Greedy

namespace Erdos104Greedy
open Finset
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq ι]

theorem absolute_total (W : Finset ι) (f : ι → H) (L : ι → ℝ)
    (ho : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → 0 ≤ defect f L i j) :
    (∑ i ∈ W, ∑ j ∈ W, |defect f L i j|) =
      (∑ ij ∈ (W ×ˢ W).filter (fun v => v.1 ≠ v.2), defect f L ij.1 ij.2) +
        (∑ i ∈ W, |defect f L i i|) := by
  have hh (i : ι) (hi : i ∈ W) : (∑ j ∈ W, |defect f L i j|) =
      (∑ j ∈ W, if i ≠ j then defect f L i j else 0) + |defect f L i i| := by
    rw [← sum_erase_add _ _ hi]
    congr 1
    rw [← sum_erase_add _ _ hi]
    simp only [ne_eq, not_true_eq_false, if_false, add_zero]
    apply sum_congr rfl
    intro j hj
    have hm := mem_erase.mp hj
    simp [hm.1.symm,abs_of_nonneg (ho i hi j hm.2 hm.1.symm)]
  rw [sum_filter, sum_product, ← sum_add_distrib]
  exact sum_congr rfl hh

#print axioms absolute_total
end Erdos104Greedy
