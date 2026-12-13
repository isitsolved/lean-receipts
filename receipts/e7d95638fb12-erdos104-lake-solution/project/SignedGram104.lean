import LayerGram104

/-! Same Gram argument as LayerGram104, using Design.cut directly. -/

open scoped BigOperators RealInnerProductSpace
open Finset

namespace Erdos104Valuation
variable {ι β Λ α : Type} [DecidableEq ι]
  [Fintype Λ] [Fintype α] [DecidableEq α]

theorem layer_gram_cut {W : Finset ι} {K : Finset β} {support : β → Finset ι} {γ : ℝ}
    (hW : 2 ≤ W.card) (hγ : 0 < γ) (ground : ∀ e ∈ K, support e ⊆ W)
    (cut : Erdos104.Poincare.Cut W (Erdos104.Poincare.directed K support) γ)
    (k : ℕ) (wU wR : Λ → ℝ) (A B : Λ → ι → α) (I : Λ → ι → ℝ)
    (hU : ∀ t, 0 ≤ wU t) (hR : ∀ t, 0 ≤ wR t) (hI : ∀ t i, 0 ≤ I t i)
    (hzero : ∀ i ∈ W, ∀ j ∈ W, i ≠ j →
      (∑ t, wU t * matchScore A B t i j) + (∑ t, wR t * matchScore A B t i j) = 0)
    (hn : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → 0 ≤ omission wR A B I (i,j)) :
    let R := 2 * ∑ t, wU t
    let C := max (1/γ) (16/γ^2)
    let δ := (W.card : ℝ)^2 * R / Real.sqrt (k+1)
    ∑ v ∈ (W ×ˢ W).filter (fun v => v.1 ≠ v.2), omission wR A B I v ≤
      C * ((∑ v ∈ Erdos104.Poincare.directed K support, omission wR A B I v) +
        (W.card : ℝ) * (2*(k:ℝ)+3)^k * R + 2*δ) + δ := by
  classical
  let U := (W ×ˢ W).filter (fun v => v.1 ≠ v.2)
  let fh := feature wU A B
  let L := height wU wR I
  let R := 2 * ∑ t, wU t
  let D : ι × ι → ℝ := fun v => (L v.1 + L v.2)/2 - ⟪fh v.1,fh v.2⟫
  have hdef (v : ι × ι) (vi : v.1 ∈ W) (vj : v.2 ∈ W) (hv : v.1 ≠ v.2) :
      D v = omission wR A B I v := actual_defect wU wR hU A B I v.1 v.2 (hzero _ vi _ vj hv)
  have hRp : 0 ≤ R := mul_nonneg (by norm_num) (sum_nonneg (fun t _ => hU t))
  have hf : ∀ i ∈ W, ‖fh i‖^2 ≤ R := fun i _ => (norm_feature wU hU A B i).le
  have hl : ∀ i ∈ W, 0 ≤ L i := fun i _ => height_nonnegative wU wR I i hU hR (fun t => hI t i)
  have ho : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → 0 ≤ D (i,j) := by
    intro i hi j hj hij
    rw [hdef (i,j) hi hj hij]
    exact hn i hi j hj hij
  have h := Erdos104Greedy.gram (A := U) hW (Erdos104.Poincare.directed_sub ground)
    (filter_subset _ _) hγ cut (Erdos104Greedy.directed_symm K support) k fh L hRp hf hl ho
  dsimp only at h
  change ∑ v ∈ U, D v ≤ _ at h
  have hleft : (∑ v ∈ U, D v) = ∑ v ∈ U, omission wR A B I v := by
    apply sum_congr rfl
    intro v hv
    obtain ⟨hh,he⟩ := mem_filter.mp hv
    exact hdef v (mem_product.mp hh).1 (mem_product.mp hh).2 he
  have hright : (∑ v ∈ Erdos104.Poincare.directed K support, D v) =
      ∑ v ∈ Erdos104.Poincare.directed K support, omission wR A B I v := by
    apply sum_congr rfl
    intro v hv
    have hh := mem_product.mp (Erdos104.Poincare.directed_sub ground hv)
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hv
    exact hdef v hh.1 hh.2 (mem_filter.mp he).2
  change ∑ v ∈ U, D v ≤ _ * ((∑ v ∈ Erdos104.Poincare.directed K support, D v) + _ + _) + _ at h
  rw [hleft, hright] at h
  exact h

#print axioms layer_gram_cut
end Erdos104Valuation