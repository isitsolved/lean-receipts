import Erdos104Sparse

/-! Quantitative conversion of inherited role-record scarcity to point scarcity. -/

namespace Erdos104Expander
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] [DecidableEq E] in
/-- An induced table with at most quadratic many edges retains a linear
fraction of the parent table's vertex scale. -/
theorem size_lower (γ : ℝ) (n N h : ℕ) (hN : 0 < N)
    (hd : (γ * n / 2) * N ≤ (h : ℝ))
    (hu : (h : ℝ) ≤ (N : ℝ)^2) : γ*n/2 ≤ (N : ℝ) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact le_of_mul_le_mul_right (by simpa [pow_two] using hd.trans hu) hpos

omit [DecidableEq E] in
/-- If `b` is the mass of the selected role in the parent table relative
to the parent scale, the retained vertex fraction is at most b·8/γ³. This
form avoids taking roots or introducing a varying curve degree. -/
theorem scarcity_vertices (edges : Finset E) (support : E → Finset V)
    (W A : Finset V) (hA : A ⊆ W) (hW : 2 ≤ W.card) (γ ε : ℝ) (n : ℕ)
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hrel : γ*n/2 ≤ (W.card : ℝ))
    (minDegree : ∀ v ∈ W, γ * ((W.erase v).card : ℝ) ≤ degree edges support W v)
    (unique : ∀ e ∈ internal edges support W, (support e ∩ A).card ≤ 1)
    (hb : (bearing edges support W A).card ≤ ε * (γ/2)^3 * (n : ℝ)^2) :
    (A.card : ℝ) ≤ ε * W.card := by
  let g := γ/2
  have hg : 0 < g := by dsimp [g]; positivity
  have hw0 : (0 : ℝ) < W.card := by exact_mod_cast (show 0<W.card by omega)
  have hw2 : (2 : ℝ) ≤ W.card := by exact_mod_cast hW
  have hl (v : V) (hv : v ∈ A) : g * W.card ≤ degree edges support W v := by
    have hvW := hA hv
    have heN : (W.erase v).card + 1 = W.card := by
      rw [card_erase_of_mem hvW]; omega
    have he : ((W.erase v).card : ℝ) + 1 = W.card := by exact_mod_cast heN
    have hl' : g * W.card ≤ γ*((W.erase v).card : ℝ) := by
      dsimp [g]
      have hhalf : (W.card : ℝ)/2 ≤ ((W.erase v).card : ℝ) := by linarith
      linarith only [mul_le_mul_of_nonneg_left hhalf hγ.le]
    exact hl'.trans (minDegree v hvW)
  have hc := (bearing_lower edges support W A hl unique).trans hb
  have hm : g * (n : ℝ) ≤ W.card := by dsimp [g]; linarith only [hrel]
  have hsq : (g * (n : ℝ))^2 ≤ (W.card : ℝ)^2 :=
    pow_le_pow_left₀ (mul_nonneg hg.le (Nat.cast_nonneg _)) hm _
  have hh : ε * g^3 * (n : ℝ)^2 ≤ ε*g*(W.card : ℝ)^2 := by
    calc
      ε*g^3*(n : ℝ)^2 = ε*g*(g*(n : ℝ))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (mul_nonneg hε hg.le)
  have htot : (g * W.card) * (A.card : ℝ) ≤ (g * W.card) * (ε * W.card) := by
    calc
      (g * W.card) * (A.card : ℝ) ≤ ε*g^3*(n : ℝ)^2 := hc
      _ ≤ ε*g*(W.card : ℝ)^2 := hh
      _ = (g * W.card) * (ε * W.card) := by ring
  exact le_of_mul_le_mul_left htot (mul_pos hg hw0)

end Erdos104Expander

#print axioms Erdos104Expander.size_lower
#print axioms Erdos104Expander.scarcity_vertices
