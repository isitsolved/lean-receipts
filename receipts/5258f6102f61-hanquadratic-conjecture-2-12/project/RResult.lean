import RJac
import RProduct

/-! Results for the infinite product, conditional on the scalar identities. -/
noncomputable section
namespace BinaryHan

def hankel (c : ℝ) (n : ℕ) : ℝ :=
  (Matrix.of fun i j : Fin n => productMoment c (i.val+j.val)).det

theorem order_one (c : ℝ) : hankel c 1 = 0 := by
  simp [hankel, (product_moments c).zero]

theorem order_two (c : ℝ) : hankel c 2 = -1 := Jacobi.det_two (product_moments c)

theorem order_three (c : ℝ) : hankel c 3 = 4*(c-1) := by
  have h := product_moments c
  have a : productMoment c 2 = 2 := by simpa [h.one] using h.even 1
  have b : productMoment c 3 = 2+c := by
    simpa [h.one,a] using h.odd 1
  have d : productMoment c 4 = 4 := by
    have v := h.even 2
    norm_num [a] at v
    exact v
  unfold hankel
  rw [Matrix.det_fin_three]
  norm_num [h.zero,h.one,a,b,d]
  ring

open Jacobi

/-- A quantitative bound for the odd quotient in the original numerical observation. -/
theorem jacobi_quotient {c : ℝ} {w b : ℕ → ℝ} (hc : 1 < c)
    (law : Laws c w b) (m : ℕ) (hm : 1 ≤ m) :
    hankel c (2*m+2) * hankel c (2*m) / (hankel c (2*m+1))^2 ≤ -(c-1) := by
  have hf := product_moments c
  have hr := row_spec c (productMoment c) w b
  have hn : hankel c (2*m+1) ≠ 0 := jacobi_nonzero hc hf law (2*m+1) (by omega)
  have eq : hankel c (2*m+2) * hankel c (2*m) =
      -((b m)^2+(c-1)) * (hankel c (2*m+1))^2 := by
    unfold hankel
    rw [show 2*m+2=2*m+1+1 by omega, det_step hf law hr (2*m+1) (by omega),
      det_step hf law hr (2*m) (by omega), diag_odd hf law hr m hm]
    ring
  rw [eq, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  linarith [sq_nonneg (b m)]

end BinaryHan
