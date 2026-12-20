import E19.Bounds

/-!
The scalar reduction for a balanced triple with lengths a,a,c.
All square roots are specified by equations and signs.
-/
namespace E19.Balanced

theorem allocation {a c D x y z w A C : ℝ}
    (hc : 0 ≤ c) (hle : c ≤ a) (hD : D = a^2*c^2-c^4/4)
    (hx : 0 ≤ x) (hx2 : x^2 = 3*c^2/4) (hy : 0 ≤ y) (hy2 : y^2 = 3-3*a^2+x^2)
    (hz : z^2 = 9*(a^2-D)) (hw : 0 ≤ w) (hw2 : w^2 = 9*(c^2-D))
    (hA : A^2 = 3-3*c^2/2+z) (hC : 0 ≤ C) (hC2 : C^2 = 3+3*c^2/2-3*a^2+w) :
    C + A^2/2 ≤ 4 := by
  have hs : 3*x^2+y^2 ≤ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ a+c by linarith)]
  have hz' : z^2 = 9-9*x^2-(3-4*x^2)*y^2 := by
    rw [hz, hD, hy2, hx2]
    ring
  have hxy : (2*x*y)^2 = w^2 := by
    rw [mul_pow, mul_pow, hy2, hx2, hw2, hD]
    ring
  have hw' : w = 2*x*y := by
    have hp : 0 ≤ 2*x*y := by positivity
    nlinarith only [hp, hw, hxy]
  have hC' : C = x+y := by
    have hsq : C^2 = (x+y)^2 := by
      rw [hC2, hw']
      linarith only [hy2, hx2]
    nlinarith only [hC, hx, hy, hsq]
  linarith only [root_bound hx hs hz', hC', hA, hx2]

/-- The bound on the two negative eigenvalues of a pure state's
partial transpose, written in terms of its Schmidt coefficients. -/
theorem schmidt {p q r : ℝ} (h : p^2 + q^2 + r^2 = 1) :
    2 * (p*(q+r))^2 ≤ 1 := by
  have h₁ := mul_nonneg (sq_nonneg p) (sq_nonneg (q-r))
  have h₂ := sq_nonneg (p^2-q^2-r^2)
  have h₃ : (p^2+q^2+r^2)^2 = 1 := by rw [h]; norm_num
  linarith only [h₁, h₂, h₃]

end E19.Balanced
