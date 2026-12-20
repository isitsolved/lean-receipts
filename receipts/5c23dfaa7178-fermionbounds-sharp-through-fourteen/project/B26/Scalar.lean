import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A three-way split of a single pair site. The six real variables are the
conditional root-mean-squares for the three parts, with the site present
or absent. The proof retains the sharp constant even at the boundary.
-/
namespace B26
noncomputable section

theorem site_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x u y v z w : ℝ) :
    (a + b + c) * (a*x*v*w + b*u*y*w + c*u*v*z)^2 ≤
      (a*x^2 + (b+c)*u^2) * (b*y^2 + (a+c)*v^2) * (c*z^2 + (a+b)*w^2) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst a b
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ h
  rw [← sub_nonneg]
  have decomp :
      (a+b) * ((a*x^2 + (b+c)*u^2) * (b*y^2 + (a+c)*v^2) * (c*z^2 + (a+b)*w^2)) -
      (a+b) * ((a+b+c) * (a*x*v*w + b*u*y*w + c*u*v*z)^2) =
      a*b*((a+b)*(x*y-u*v)^2 + c*(x*v-u*y)^2)*(c*z^2+(a+b)*w^2) +
      (a+b+c)*c*((a*x*v+b*u*y)*z-(a+b)*u*v*w)^2 := by ring
  rw [decomp]
  positivity

end
end B26
