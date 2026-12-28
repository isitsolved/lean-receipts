import QiVariance
import QiBridge

/-!
# Strict concavity in Qi's eighth conjecture

B_n is the normalized remainder for arcsine after truncation at degree 2n.
Equivalently it is the normalized remainder of the arcsine quotient starting
with x^(2n). The proof uses strict supporting quadratic bounds on (-1,1).
-/
open Set Real
noncomputable section
namespace QiSine
set_option maxHeartbeats 2500000

theorem in_range {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : InRange x := by
  unfold InRange
  nlinarith [hx.1,hx.2]

theorem strict_ratio (n : ℕ) : StrictConcaveOn ℝ (Ioo (-1:ℝ) 1) (ratio n) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  have hz : InRange z := in_range ((convex_Ioo (-1:ℝ) 1) hx hy ha.le hb.le hab)
  have h := slope_neg n hz
  have he : a*(x^2-z^2)+b*(y^2-z^2) = a*b*(x-y)^2 := by
    unfold z
    linear_combination -(a*x^2+b*y^2+(a*x+b*y)^2)*hab
  have hp : 0 < a*(x^2-z^2)+b*(y^2-z^2) := by
    rw [he]
    exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  change _ < ratio n z
  have hs := mul_neg_of_neg_of_pos h hp
  linear_combination a * support n (in_range hx) hz + b * support n (in_range hy) hz +
    ratio n z * hab + hs

def B (n : ℕ) := QiGeneral.R 1 n

theorem B_zero (n : ℕ) : B n 0 = 1 := QiGeneral.rzero (by decide) _

/-- Original finite Taylor subtraction for |x|<1, x≠0 (in fact valid for all x≠0). -/
theorem B_exact (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    B n x =
      (arcsin x - ∑ i ∈ Finset.range (2*n+1), QiGeneral.C arcsin i * x^i) /
        (QiGeneral.C arcsin (2*n+1) * x^(2*n+1)) := by
  have he : QiGeneral.shifted arcsin (2*n+1) = J n := by
    have h (k : ℕ) :
        QiGeneral.shifted arcsin (k+1) = QiGeneral.shifted (QiGeneral.G 1) k := by
      induction k with
      | zero =>
        unfold QiGeneral.G
        simp [QiGeneral.shifted, QiGeneral.A]
      | succ k ih =>
        change dslope (QiGeneral.shifted arcsin (k+1)) 0 = dslope (QiGeneral.shifted (QiGeneral.G 1) k) 0
        rw [ih]
    exact h _
  have hp := QiGeneral.gpos (show 0 < 1 by decide) n
  have hc : QiGeneral.C arcsin (2*n+1) = QiGeneral.g 1 n := by
    have h := congrArg (fun f : ℝ → ℝ => QiGeneral.C f 0) he
    unfold J at h
    dsimp only at h
    rw [QiGeneral.Cshift QiGeneral.arcsinAn, QiGeneral.Cshift (QiGeneral.gAn _)] at h
    exact h
  have ht := QiGeneral.shifted_exact QiGeneral.arcsinAn (2*n+1) x
  rw [he] at ht
  rw [hc, ← ht, add_sub_cancel_left]
  change (QiGeneral.g 1 n)⁻¹ * J n x = _
  field_simp

theorem ratio_B (n : ℕ) {x : ℝ} (hx : InRange x) :
    B n x / B (n+1) x = (P (n+1)/P n) * ratio n x := by
  unfold B ratio
  rw [normalized _ hx, normalized _ hx, div_div_eq_mul_div]
  ring

theorem eighth_conjecture (n : ℕ) :
    StrictConcaveOn ℝ (Ioo (-1:ℝ) 1) (fun x => B n x / B (n+1) x) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := (convex_Ioo (-1:ℝ) 1) hx hy ha.le hb.le hab
  dsimp only
  rw [ratio_B n (in_range hx), ratio_B n (in_range hy), ratio_B n (in_range hz)]
  have h := mul_lt_mul_of_pos_left ((strict_ratio n).2 hx hy hxy ha hb hab)
    (div_pos (pp (n+1)) (pp n))
  simp only [smul_eq_mul] at h ⊢
  linear_combination h

end QiSine

#print axioms QiSine.B_exact
#print axioms QiSine.eighth_conjecture

