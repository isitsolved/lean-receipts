import GreedyStep

open scoped BigOperators RealInnerProductSpace

namespace Erdos104Greedy
variable {ι : Type*}

noncomputable def pairSlack (r : ι → ℝ) (ij : ι × ι) :=
  (r ij.1 + r ij.2)/2

theorem sumSlack_le (W : Finset ι) (E : Finset (ι × ι)) (he : E ⊆ W ×ˢ W)
    (r : ι → ℝ) (hp : ∀ i ∈ W, 0 ≤ r i) :
    ∑ v ∈ E, pairSlack r v ≤ (W.card : ℝ) * ∑ i ∈ W, r i := by
  classical
  calc
    _ ≤ ∑ v ∈ W ×ˢ W, pairSlack r v := by
      apply Finset.sum_le_sum_of_subset_of_nonneg he
      intro v hv _
      have ha := Finset.mem_product.mp hv
      dsimp [pairSlack]
      linarith [hp _ ha.1, hp _ ha.2]
    _ = _ := by
      simp only [pairSlack, ← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_product, Finset.sum_product]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      rw [← Finset.mul_sum]
      ring

theorem transfer (A E : Finset (ι × ι)) (D dist err : ι × ι → ℝ) (r : ι → ℝ)
    (C η δ : ℝ) (hC : 0 ≤ C)
    (hD : ∀ v, D v = pairSlack r v + dist v/2 - err v)
    (hpos : ∑ v ∈ A, pairSlack (fun i => max (r i) 0) v ≤
        C * ∑ v ∈ E, pairSlack (fun i => max (r i) 0) v)
    (hdist : ∑ v ∈ A, dist v ≤ C * ∑ v ∈ E, dist v)
    (hn : ∑ v ∈ E, pairSlack (fun i => max (-r i) 0) v ≤ η)
    (hEa : ∑ v ∈ E, |err v| ≤ δ) (hAa : ∑ v ∈ A, |err v| ≤ δ) :
    ∑ v ∈ A, D v ≤ C * ((∑ v ∈ E, D v) + η + δ) + δ := by
  have hr (i : ι) : r i = max (r i) 0 - max (-r i) 0 := by
    rcases le_total (r i) 0 with h|h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  let P := pairSlack fun i => max (r i) 0
  let M := pairSlack fun i => max (-r i) 0
  have heq (F : Finset (ι × ι)) :
      ∑ v ∈ F, D v = (∑ v ∈ F, P v) - (∑ v ∈ F, M v) +
        (∑ v ∈ F, dist v)/2 - (∑ v ∈ F, err v) := by
    calc
      _ = ∑ v ∈ F, (P v - M v + dist v/2 - err v) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hD]
        dsimp [P, M, pairSlack]
        conv_lhs =>
          congr
          congr
          congr
          congr
          · rw [hr v.1]
          · rw [hr v.2]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_div]
  have hEE : (∑ v ∈ E, err v) ≤ δ := (Finset.sum_le_sum (fun v _ => le_abs_self (err v))).trans hEa
  have hAA : -(∑ v ∈ A, err v) ≤ δ := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum (fun v _ => neg_le_abs (err v))).trans hAa
  have hMn : 0 ≤ ∑ v ∈ A, M v :=
    Finset.sum_nonneg (fun v _ => div_nonneg
      (add_nonneg (le_max_right _ _) (le_max_right _ _)) (by norm_num))
  have h1 : (∑ v ∈ E, P v) + (∑ v ∈ E, dist v)/2 ≤
      (∑ v ∈ E, D v) + η + δ := by linarith only [heq E, hn, hEE]
  have h2 := mul_le_mul_of_nonneg_left h1 hC
  change (∑ v ∈ A, P v) ≤ C * ∑ v ∈ E, P v at hpos
  nlinarith only [heq A, hpos, hdist, hAA, hMn, h2]

#print axioms sumSlack_le
#print axioms transfer
end Erdos104Greedy

namespace Erdos104Greedy
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem rows {W : Finset ι} {E : Finset (ι × ι)} {a : ℝ}
    (p : ι × ι → ι) (hm : ∀ v ∈ E, p v ∈ W)
    (hd : ∀ i ∈ W, a ≤ ((E.filter fun v => p v = i).card : ℝ))
    (r : ι → ℝ) (hr : ∀ i ∈ W, 0 ≤ r i) :
    a * ∑ i ∈ W, r i ≤ ∑ v ∈ E, r (p v) := by
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hm (fun v => r (p v))]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ ((E.filter fun v => p v = i).card : ℝ) * r i :=
      mul_le_mul_of_nonneg_right (hd i hi) (hr i hi)
    _ = _ := by
      simp only [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl (fun v hv => congrArg r (Finset.mem_filter.mp hv).2.symm)

theorem slack_compare {W : Finset ι} {A E : Finset (ι × ι)} {γ C : ℝ}
    (ha : A ⊆ W ×ˢ W) (he : E ⊆ W ×ˢ W) (hC : 0 ≤ C) (hγC : 1 ≤ C*γ)
    (deg₁ : ∀ i ∈ W, γ * (W.card : ℝ) ≤ ((E.filter fun v => v.1 = i).card : ℝ))
    (deg₂ : ∀ i ∈ W, γ * (W.card : ℝ) ≤ ((E.filter fun v => v.2 = i).card : ℝ))
    (r : ι → ℝ) (hr : ∀ i ∈ W, 0 ≤ r i) :
    ∑ v ∈ A, pairSlack r v ≤ C * ∑ v ∈ E, pairSlack r v := by
  have h1 := rows Prod.fst (fun v hv => (Finset.mem_product.mp (he hv)).1) deg₁ r hr
  have h2 := rows Prod.snd (fun v hv => (Finset.mem_product.mp (he hv)).2) deg₂ r hr
  have hb : γ*((W.card : ℝ) * ∑ i ∈ W, r i) ≤ ∑ v ∈ E, pairSlack r v := by
    simp only [pairSlack, ← Finset.sum_div, Finset.sum_add_distrib]
    linarith only [h1,h2]
  have hp : 0 ≤ (W.card : ℝ) * ∑ i ∈ W, r i := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg hr)
  calc
    _ ≤ (W.card : ℝ) * ∑ i ∈ W, r i := sumSlack_le W A ha r hr
    _ ≤ (C*γ)*((W.card : ℝ) * ∑ i ∈ W, r i) := by
      simpa using mul_le_mul_of_nonneg_right hγC hp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hC

#print axioms rows
#print axioms slack_compare
end Erdos104Greedy
