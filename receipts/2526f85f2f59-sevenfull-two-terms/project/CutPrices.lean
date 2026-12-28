import LargeJump

/-! Rational minimum costs for the two cuts at R. -/
noncomputable section
namespace Prizmic

theorem cost_span (R : ℕ) {x a b y : ℕ} (hx : 0 < x) (hxa : x ≤ a) (hab : a ≤ b)
    (hby : b ≤ y) : cost R a b ≤ cost R x y := by
  unfold cost g
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub (weight_span x a b y hx hxa hab hby) le_rfl)
       (Real.sqrt_nonneg _)) (sq_nonneg _)

theorem low_one_cost {R x : ℕ} (hR : 10 ≤ R) (hx : 0 < x) (hlt : x < R) :
    (1:ℝ)/8 ≤ cost R x R := by
  have hr : (10:ℝ) ≤ R := by exact_mod_cast hR
  have hp : (0:ℝ) < R := by linarith only [hr]
  refine le_trans ?_ (cost_span R hx (a:=R-1) (b:=R) (by omega) (by omega) le_rfl)
  refine le_trans ?_ (cost_bounds R (a:=R-1) (b:=R) (by omega) (by omega)).1
  rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  rw [show (R:ℝ)-((R:ℝ)-1)=1 by ring]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hr]

theorem low_two_cost {R x : ℕ} (hR : 10 ≤ R) (hx : 0 < x) (hlt : x+2 ≤ R) :
    (1:ℝ)/2 < cost R x R := by
  have hr : (10:ℝ) ≤ R := by exact_mod_cast hR
  refine lt_of_lt_of_le ?_ (cost_span R hx (a:=R-2) (b:=R) (by omega) (by omega) le_rfl)
  refine lt_of_lt_of_le ?_ (cost_bounds R (a:=R-2) (b:=R) (by omega) (by omega)).1
  rw [Nat.cast_sub (by omega : 2 ≤ R)]
  push_cast
  rw [show (R:ℝ)-((R:ℝ)-2)=2 by ring]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [hr]

theorem high_two_cost {R y : ℕ} (hR : 10 ≤ R) (hlt : R+2 ≤ y) :
    (2:ℝ)/5 ≤ cost R R y := by
  have hr : (10:ℝ) ≤ R := by exact_mod_cast hR
  refine le_trans ?_ (cost_span R (a:=R) (b:=R+2) (by omega) le_rfl (by omega) hlt)
  refine le_trans ?_ (cost_bounds R (a:=R) (b:=R+2) (by omega) (by omega)).1
  push_cast
  rw [show (R:ℝ)+2-(R:ℝ)=2 by ring]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hr,sq_nonneg ((R:ℝ)-10)]

theorem high_three_cost {R y : ℕ} (hR : 10 ≤ R) (hlt : R+3 ≤ y) :
    (4:ℝ)/5 ≤ cost R R y := by
  have hr : (10:ℝ) ≤ R := by exact_mod_cast hR
  refine le_trans ?_ (cost_span R (a:=R) (b:=R+3) (by omega) le_rfl (by omega) hlt)
  refine le_trans ?_ (cost_bounds R (a:=R) (b:=R+3) (by omega) (by omega)).1
  push_cast
  rw [show (R:ℝ)+3-(R:ℝ)=3 by ring]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hr,sq_nonneg ((R:ℝ)-10)]

end Prizmic
end
#print axioms Prizmic.high_three_cost
#print axioms Prizmic.low_two_cost

