import GreedyStep

open scoped BigOperators RealInnerProductSpace

namespace Erdos104Greedy
open Finset
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def defect (f : ι → H) (L : ι → ℝ) (i j : ι) :=
    (L i + L j)/2 - ⟪f i, f j⟫

theorem moment_identity (W : Finset ι) (w : ι → ℝ) (f : ι → H) (L : ι → ℝ)
    (hz : ∑ i ∈ W, w i = 0) :
    ‖∑ i ∈ W, w i • f i‖^2 = -∑ i ∈ W, ∑ j ∈ W, w i * w j * defect f L i j := by
  have hi (i : ι) : (∑ j ∈ W, w i * w j * (L i /2)) = 0 := by
    simp only [mul_assoc, ← mul_sum, ← sum_mul, hz, zero_mul, mul_zero]
  have hj : (∑ i ∈ W, ∑ j ∈ W, w i * w j * (L j /2)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp only [mul_assoc, ← sum_mul, hz, zero_mul]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  have hc (i j : ι) : w j * (w i * ⟪f i, f j⟫) =
      w i * w j * (L i/2) + w i * w j * (L j/2) - w i*w j*defect f L i j := by
    unfold defect
    ring
  simp only [hc, sum_sub_distrib, sum_add_distrib, hi, hj, zero_add, zero_sub]

theorem moment (W : Finset ι) (w : ι → ℝ) (f : ι → H) (L : ι → ℝ)
    (hz : ∑ i ∈ W, w i = 0) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i ∈ W, |w i| ≤ M) :
    ‖∑ i ∈ W, w i • f i‖^2 ≤ M^2 * ∑ i ∈ W, ∑ j ∈ W, |defect f L i j| := by
  rw [moment_identity W w f L hz, ← sum_neg_distrib]
  simp only [← sum_neg_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  calc
    _ ≤ |w i * w j * defect f L i j| := neg_le_abs _
    _ ≤ _ := by
      rw [abs_mul, abs_mul, sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw i hi) (hw j hj)
        (abs_nonneg _) hM) (abs_nonneg _)

#print axioms moment_identity
#print axioms moment
end Erdos104Greedy

namespace Erdos104Greedy
open Finset
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem moment_probability (W : Finset ι) (hW : 0 < W.card)
    (μ : ι → ℝ) (f : ι → H) (L : ι → ℝ)
    (hμ : ∑ i ∈ W, μ i = 1) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ i ∈ W, 0 ≤ μ i ∧ μ i ≤ C/(W.card : ℝ)) :
    ‖∑ i ∈ W, (μ i - 1/(W.card : ℝ)) • f i‖^2 ≤
      ((1+C)/(W.card : ℝ))^2 * ∑ i ∈ W, ∑ j ∈ W, |defect f L i j| := by
  have hN : 0 < (W.card : ℝ) := Nat.cast_pos.mpr hW
  apply moment W _ f L
  · rw [sum_sub_distrib, hμ, sum_const, nsmul_eq_mul]
    field_simp [hN.ne']
    ring
  · positivity
  · intro i hi
    calc
      _ ≤ |μ i| + |1/(W.card : ℝ)| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (hu i hi).1, abs_of_nonneg (by positivity : 0 ≤ 1/(W.card : ℝ)),
          add_div]
        linarith only [(hu i hi).2]

#print axioms moment_probability
end Erdos104Greedy
