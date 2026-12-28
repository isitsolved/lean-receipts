import QiBounds

/-!
# The normalized remainder at any truncation order
Repeated divided differences give the analytic extension across the origin.
-/
open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace QiGeneral
set_option maxHeartbeats 2200000

def shifted (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | k+1 => dslope (shifted f k) 0

theorem shiftedAn {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    AnalyticAt ℝ (shifted f k) 0 := by
  induction k with
  | zero => exact hf
  | succ k ih => exact slopeAnalytic ih

theorem Cshift {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k j : ℕ) :
    C (shifted f k) j = C f (k+j) := by
  induction k generalizing j with
  | zero => simp [shifted]
  | succ k ih =>
    rw [shifted, Cslope (shiftedAn hf k), ih, show k+1+j=k+(j+1) by omega]

theorem shifted_exact {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range k, C f i * x^i) + x^k * shifted f k x = f x := by
  induction k with
  | zero => simp [shifted]
  | succ k ih =>
    have hx := sub_smul_dslope (shifted f k) 0 x
    rw [sub_zero, smul_eq_mul, ← C0 (shifted f k), Cshift hf, Nat.add_zero] at hx
    rw [Finset.sum_range_succ, shifted, pow_succ, mul_assoc, hx]
    linear_combination ih

/-- R represents truncation at degree 2d−1, i.e. d=n+1 in the question. -/
def R (q d : ℕ) (x : ℝ) := (g q d)⁻¹ * shifted (G q) (2*d) x

theorem rAn (q d : ℕ) : AnalyticAt ℝ (R q d) 0 :=
  analyticAt_const.mul (shiftedAn (gAn q) _)

theorem Cr (q d i : ℕ) : C (R q d) i = C (G q) (2*d+i) / g q d := by
  unfold R
  rw [Cscale (shiftedAn (gAn q) _), Cshift (gAn q), div_eq_inv_mul]

theorem Cr_even (q d i : ℕ) : C (R q d) (2*i) = g q (d+i) / g q d := by
  rw [Cr, ← mul_add]
  rfl

theorem Cr_odd {q : ℕ} (hq : 0 < q) (d i : ℕ) : C (R q d) (2*i+1) = 0 := by
  rw [Cr, ← add_assoc, ← mul_add, oddC hq, zero_div]

theorem rzero {q : ℕ} (hq : 0 < q) (d : ℕ) : R q d 0 = 1 := by
  rw [← C0 (R q d), Cr, Nat.add_zero]
  exact div_self (gpos hq d).ne'

theorem r_exact {q : ℕ} (hq : 0 < q) (d : ℕ) (x : ℝ) :
    R q d x = if x = 0 then 1 else
      ((Real.arcsin x / x)^q - ∑ i ∈ Finset.range (2*d), C (G q) i * x^i) /
        (g q d * x^(2*d)) := by
  split_ifs with hx
  · rw [hx, rzero hq]
  have ha : A x = Real.arcsin x / x := by
    simp [A, dslope_of_ne _ hx, slope_def_field]
  have he := shifted_exact (gAn q) (2*d) x
  rw [G, ha] at he
  have hp := gpos hq d
  unfold R
  field_simp
  linear_combination he

def L (q d : ℕ) (x : ℝ) := Real.log (R q d x)

theorem lAn {q : ℕ} (hq : 0 < q) (d : ℕ) : AnalyticAt ℝ (L q d) 0 :=
  (((rAn q d).contDiffAt (n := ω)).log (by rw [rzero hq]; norm_num)).analyticAt

theorem log_rec {q : ℕ} (hq : 0 < q) (d n : ℕ) :
    (∑ i ∈ Finset.range (n+1), C (deriv (L q d)) i * C (R q d) (n-i)) =
      ((n:ℝ)+1) * C (R q d) (n+1) := by
  have he : (fun x => deriv (L q d) x * R q d x) =ᶠ[𝓝 (0:ℝ)] deriv (R q d) := by
    filter_upwards [(rAn q d).eventually_analyticAt, (rAn q d).continuousAt.eventually_ne
      (show R q d 0 ≠ 0 by rw [rzero hq]; norm_num)] with x hx hn
    unfold L
    rw [deriv.log hx.differentiableAt hn, div_mul_cancel₀ _ hn]
  rw [← Cmul (lAn hq d).deriv (rAn q d), Ceq he, Cder]

theorem log_four {q : ℕ} (hq : 0 < q) (d : ℕ) :
    C (L q d) 4 = C (R q d) 4 - (C (R q d) 2)^2 / 2 := by
  have ho₁ : C (R q d) 1 = 0 := Cr_odd hq d 0
  have ho₃ : C (R q d) 3 = 0 := Cr_odd hq d 1
  have hs := log_rec hq d 1
  have ht := log_rec hq d 3
  norm_num [Finset.sum_range_succ, Cder, ho₁, ho₃, rzero hq] at hs ht
  linear_combination ht / 4 - C (R q d) 2 * hs / 2

end QiGeneral

