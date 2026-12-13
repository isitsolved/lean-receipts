import GreedyTransfer
import G2Poincare104

open scoped BigOperators RealInnerProductSpace

namespace Erdos104Greedy
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem minRows {W : Finset ι} {E : Finset (ι × ι)} {γ : ℝ}
    (hW : 2 ≤ W.card) (hcut : Erdos104.Poincare.Cut W E γ)
    (hsym : ∀ v, (v : ι × ι) ∈ E → v.swap ∈ E) :
    (∀ i ∈ W, γ * (W.card : ℝ) ≤ ((E.filter fun v => v.1 = i).card : ℝ)) ∧
    (∀ i ∈ W, γ * (W.card : ℝ) ≤ ((E.filter fun v => v.2 = i).card : ℝ)) := by
  have row i (hi : i ∈ W) : γ * (W.card : ℝ) ≤ ((E.filter fun v => v.1 = i).card : ℝ) := by
    have hh := hcut {i} (singleton_subset_iff.mpr hi) (by simpa using hW)
    simp only [card_singleton, Nat.cast_one, mul_one] at hh
    refine hh.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro v hv
    simp only [mem_filter, mem_singleton] at hv ⊢
    exact ⟨hv.1,hv.2.1⟩
  refine ⟨row, fun i hi => (row i hi).trans ?_⟩
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn Prod.swap ?_ (fun a _ b _ h => Prod.swap_injective h)
  intro v hv
  exact mem_filter.mpr ⟨hsym _ (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩

theorem gram_given
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : Finset ι} {E A : Finset (ι × ι)} {γ R η : ℝ}
    (hW : 2 ≤ W.card) (hE : E ⊆ W ×ˢ W) (hA : A ⊆ W ×ˢ W)
    (hγ : 0 < γ) (hcut : Erdos104.Poincare.Cut W E γ)
    (hsym : ∀ v, (v : ι × ι) ∈ E → v.swap ∈ E)
    {k : ℕ} (f g : ι → H) (c : ι → Fin k → ℝ) (L : ι → ℝ)
    (hR : 0 ≤ R)
    (hc : ∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫ + ∑ l, c i l * c j l)
    (ht : tail W g ≤ ((W.card : ℝ) * R)^2 / (k + 1))
    (hn : ∑ i ∈ W, max (-(L i - ∑ l, c i l ^ 2)) 0 ≤ η) :
    let D : ι × ι → ℝ := fun v => (L v.1 + L v.2)/2 - ⟪f v.1, f v.2⟫
    let C := max (1/γ) (16/γ^2)
    let δ := (W.card : ℝ)^2 * R / Real.sqrt (k+1)
    ∑ v ∈ A, D v ≤ C * ((∑ v ∈ E, D v) + (W.card : ℝ) * η + δ) + δ := by
  dsimp only
  let D : ι × ι → ℝ := fun v => (L v.1 + L v.2)/2 - ⟪f v.1, f v.2⟫
  let d : ι × ι → ℝ := fun v => ∑ l, (c v.1 l - c v.2 l)^2
  let r := fun i => L i - ∑ l, c i l ^ 2
  let err : ι × ι → ℝ := fun v => ⟪g v.1, g v.2⟫
  let C := max (1/γ) (16/γ^2)
  let δ := (W.card : ℝ)^2 * R / Real.sqrt (k+1)
  change ∑ v ∈ A, D v ≤ C * ((∑ v ∈ E, D v) + (W.card : ℝ)*η + δ) + δ
  have hmul : 1 ≤ C * γ := by
    have hh : 1/γ ≤ C := le_max_left _ _
    exact (div_le_iff₀ hγ).mp hh
  have hC : 0 ≤ C := (by positivity : (0:ℝ) ≤ 1/γ).trans (le_max_left _ _)
  obtain ⟨d₁,d₂⟩ := minRows hW hcut hsym
  apply transfer A E D d err r C ((W.card : ℝ)*η) δ hC
  · intro v
    exact defect_identity f g c L hc v.1 v.2
  · exact slack_compare hA hE hC hmul d₁ d₂ _ (fun _ _ => le_max_right _ _)
  · have hd : ∀ v, 0 ≤ d v := fun _ => sum_nonneg (fun _ _ => sq_nonneg _)
    have h := Erdos104.Poincare.coordinates hE hγ.le hcut univ c
    have ha : ∑ v ∈ A, d v ≤ ∑ v ∈ W ×ˢ W, d v :=
      sum_le_sum_of_subset_of_nonneg hA (fun v _ _ => hd v)
    have hγ₂ : 0 < γ^2 := by positivity
    have h₀ : ∑ v ∈ W ×ˢ W, d v ≤ (16/γ^2) * ∑ v ∈ E, d v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hγ₂]
      simpa only [mul_comm, d] using h
    exact ha.trans (h₀.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sum_nonneg fun v _ => hd v)))
  · exact (sumSlack_le W E hE _ (fun _ _ => le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hn (by positivity))
  · exact tail_abs hR k ht E hE
  · exact tail_abs hR k ht A hA

#print axioms minRows
#print axioms gram_given
end Erdos104Greedy

namespace Erdos104Greedy
open Finset

theorem blockPSD {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ι → H) (C : Finset ι) :
    0 ≤ ∑ i ∈ C, ∑ j ∈ C, ⟪g i, g j⟫ := by
  rw [← show ⟪(∑ i ∈ C, g i), (∑ j ∈ C, g j)⟫ =
    ∑ i ∈ C, ∑ j ∈ C, ⟪g i, g j⟫ by rw [sum_inner]; simp only [inner_sum]]
  rw [real_inner_self_eq_norm_sq]
  positivity

theorem directed_symm {ι β : Type} [DecidableEq ι] (K : Finset β) (support : β → Finset ι)
    (v : ι × ι) (hv : v ∈ Erdos104.Poincare.directed K support) :
    v.swap ∈ Erdos104.Poincare.directed K support := by
  rcases mem_biUnion.mp hv with ⟨e,he,hv⟩
  have hh := mem_filter.mp hv
  have hh' := mem_product.mp hh.1
  exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_product.mpr ⟨hh'.2,hh'.1⟩, Ne.symm hh.2⟩⟩

#print axioms blockPSD
#print axioms directed_symm
end Erdos104Greedy

namespace Erdos104Greedy
open Finset
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem greedy_inputs
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Finset ι) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) (f : ι → H) (L : ι → ℝ)
    (hF : ∀ i ∈ W, ‖f i‖^2 ≤ R) (hL : ∀ i ∈ W, 0 ≤ L i) :
    ∃ (c : ι → Fin k → ℝ) (g : ι → H),
      (∀ i j, ⟪f i, f j⟫ = ⟪g i, g j⟫ + ∑ l, c i l * c j l) ∧
      tail W g ≤ ((W.card : ℝ)*R)^2/(k+1) ∧
      (∀ i ∈ W, (∑ l, c i l^2) ≤ R) ∧
      (∀ i ∈ W, -R ≤ (L i + L i)/2 - ⟪f i, f i⟫) ∧
      (∀ C : Finset ι, 0 ≤ ∑ i ∈ C, ∑ j ∈ C, ⟪g i, g j⟫) := by
  obtain ⟨c,g,hc,hn,ht⟩ := greedy W hR k f hF
  refine ⟨c,g,hc,ht,?_,?_,blockPSD g⟩
  · intro i hi
    linarith only [hn i,hF i hi,sq_nonneg ‖g i‖]
  · intro i hi
    rw [real_inner_self_eq_norm_sq]
    linarith only [hL i hi,hF i hi]

#print axioms greedy_inputs
end Erdos104Greedy
