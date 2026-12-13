import GreedyGraph
import G2Negative104

open scoped BigOperators RealInnerProductSpace

namespace Erdos104Greedy
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem gram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {W : Finset ι} {E A : Finset (ι × ι)} {γ R : ℝ}
    (hW : 2 ≤ W.card) (hE : E ⊆ W ×ˢ W) (hA : A ⊆ W ×ˢ W)
    (hγ : 0 < γ) (hcut : Erdos104.Poincare.Cut W E γ)
    (hsym : ∀ v, (v : ι × ι) ∈ E → v.swap ∈ E)
    (k : ℕ) (f : ι → H) (L : ι → ℝ)
    (hR : 0 ≤ R) (hF : ∀ i ∈ W, ‖f i‖^2 ≤ R) (hL : ∀ i ∈ W, 0 ≤ L i)
    (ho : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → 0 ≤ (L i + L j)/2 - ⟪f i, f j⟫) :
    let D : ι × ι → ℝ := fun v => (L v.1 + L v.2)/2 - ⟪f v.1, f v.2⟫
    let C := max (1/γ) (16/γ^2)
    let δ := (W.card : ℝ)^2 * R / Real.sqrt (k+1)
    ∑ v ∈ A, D v ≤ C * ((∑ v ∈ E, D v) + (W.card : ℝ) * (2*(k:ℝ)+3)^k * R + 2*δ) + δ := by
  dsimp only
  obtain ⟨c,g,hc,ht,hnorm,hdiag,hpsd⟩ := greedy_inputs W hR k f L hF hL
  have hn := Erdos104.Negative.standard
    (V := W) (r := fun i => L i - ∑ l, c i l ^ 2)
    (D := fun i j => (L i + L j)/2 - ⟪f i, f j⟫)
    (tail := fun i j => ⟪g i, g j⟫)
    c hR hnorm hdiag ho (fun C _ => hpsd C)
    (fun i _ j _ => defect_identity f g c L hc i j)
  have h := gram_given hW hE hA hγ hcut hsym f g c L hR hc ht hn
  dsimp only at h
  convert h using 2
  ring

theorem gram_m3
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α β : Type} [DecidableEq α] [DecidableEq β]
    {W : Finset α} {K : Finset β} {support : β → Finset α}
    {A : Finset (α × α)} {γ R : ℝ}
    (hW : 2 ≤ W.card) (hA : A ⊆ W ×ˢ W) (hγ : 0 < γ)
    (ground : ∀ e ∈ K, support e ⊆ W)
    (part : ∀ U Z : Finset α, Disjoint U Z → U ∪ Z = W → U.card ≤ Z.card →
       γ * W.card * U.card ≤ (Erdos104Expander.graphCut K support U Z).card)
    (k : ℕ) (f : α → H) (L : α → ℝ)
    (hR : 0 ≤ R) (hF : ∀ i ∈ W, ‖f i‖^2 ≤ R) (hL : ∀ i ∈ W, 0 ≤ L i)
    (ho : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → 0 ≤ (L i + L j)/2 - ⟪f i, f j⟫) :
    let D : α × α → ℝ := fun v => (L v.1 + L v.2)/2 - ⟪f v.1, f v.2⟫
    let C := max (1/γ) (16/γ^2)
    let δ := (W.card : ℝ)^2 * R / Real.sqrt (k+1)
    ∑ v ∈ A, D v ≤ C * ((∑ v ∈ Erdos104.Poincare.directed K support, D v) +
      (W.card : ℝ) * (2*(k:ℝ)+3)^k * R + 2*δ) + δ :=
  gram hW (Erdos104.Poincare.directed_sub ground) hA hγ
    (Erdos104.Poincare.m3_cut part) (directed_symm K support) k f L hR hF hL ho

#print axioms gram
#print axioms gram_m3
end Erdos104Greedy
