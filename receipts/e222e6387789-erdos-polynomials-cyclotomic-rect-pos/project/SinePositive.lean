import SineRectangle
namespace ErdosPolynomial
open Real Finset

noncomputable def rect (a b : ℕ) (θ : ℝ) : ℝ := ∑ i ∈ range a, sineRow b (((i:ℝ)+1)*θ)

theorem cost_nonneg {x t : ℝ} (h : 0 < x) (hπ : x ≤ π) : 0 ≤ cost x t := by
  unfold cost
  exact mul_nonneg (div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩)
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).le) (sub_nonneg.mpr (cos_le_one _))

theorem cost_ge_one {x t : ℝ} (h : 0 < x) (hπ : x ≤ π/2) (tlo : π/2 ≤ t) (thi : t ≤ π+π/2) :
    1 ≤ cost x t := by
  have spos : 0 < sin (x/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have cm : sin (x/2) ≤ cos (x/2) := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [pi_pos])
  have div : 1 ≤ cos (x/2) / sin (x/2) := (one_le_div spos).mpr cm
  exact one_le_mul_of_one_le_of_one_le div (by linarith [cos_nonpos_of_pi_div_two_le_of_le tlo thi])

theorem rect_identity (a b : ℕ) (θ : ℝ) (pos : 0 < θ) (ha : (a:ℝ)*θ ≤ π)
    (hb : (b:ℝ)*θ ≤ π) (bpos : 0 < b) :
    4*rect a b θ = 2*(∑ i ∈ range a, cost (((i:ℝ)+1)*θ) ((b:ℝ)*(((i:ℝ)+1)*θ))) +
       cost ((b:ℝ)*θ) ((a:ℝ)*((b:ℝ)*θ)) + sin ((a:ℝ)*((b:ℝ)*θ)) := by
  have rows : 2*rect a b θ = (∑ i ∈ range a, cost (((i:ℝ)+1)*θ) ((b:ℝ)*(((i:ℝ)+1)*θ))) + sineRow a ((b:ℝ)*θ) := by
    unfold rect sineRow
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have bound : (i:ℝ)+1 ≤ a := by exact_mod_cast (Finset.mem_range.mp hi)
    have low : 0 < ((i:ℝ)+1)*θ := by positivity
    have high := (mul_le_mul_of_nonneg_right bound pos.le).trans ha
    have h := row_identity b (((i:ℝ)+1)*θ) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
    convert h using 2 <;> push_cast <;> ring
  have bθ : 0<(b:ℝ)*θ := by positivity
  have h := row_identity a ((b:ℝ)*θ) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
  linarith

end ErdosPolynomial
