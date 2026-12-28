import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gao's threshold for the sign of F''(0), Section 3

This file proves the elementary logarithm estimates and the global threshold
deduction from the explicit Euler–Maclaurin bounds and the derivative estimate.
The inputs concerning the special functions are hypotheses, stated below.
-/

open Set Real Filter

noncomputable section
namespace GaoThreshold

def T (q : ℝ) : ℝ := (log q)^2 / 2 - q * ((log q)^2 - 2*log q + 2) + 2

theorem T_deriv {q : ℝ} (hq : 0 < q) :
    HasDerivAt T (log q * (1/q - log q)) q := by
  have h := Real.hasDerivAt_log hq.ne'
  have h2 := h.fun_pow 2
  unfold T
  convert (((h2.div_const 2).sub ((hasDerivAt_id' q).mul
    ((h2.sub (h.const_mul 2)).add_const 2))).add_const 2) using 1
  simp only [Pi.sub_apply]
  push_cast
  field_simp
  ring

private theorem T_cont {a b : ℝ} (ha : 0 < a) : ContinuousOn T (Icc a b) :=
  fun _ hx => (T_deriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt

theorem T_lower {q : ℝ} (hq : q ∈ Icc 1 (exp 1)) : -0.22 < T q := by
  have pos : 0 < q := zero_lt_one.trans_le hq.1
  rcases le_total (log q) (1/q) with h | h
  · have mono : MonotoneOn T (Icc 1 q) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => log x * (1/x-log x))
        (convex_Icc _ _) (T_cont zero_lt_one) ?_ ?_
      · exact fun _ hx => (T_deriv (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Icc 1 q := interior_subset hx
        have xp : 0 < x := zero_lt_one.trans_le hx'.1
        exact mul_nonneg (log_nonneg hx'.1) (sub_nonneg.mpr
          ((log_le_log xp hx'.2).trans (h.trans (one_div_le_one_div_of_le xp hx'.2))))
    have hl := mono (left_mem_Icc.mpr hq.1) (right_mem_Icc.mpr hq.1) hq.1
    exact lt_of_lt_of_le (by norm_num [T]) hl
  · have anti : AntitoneOn T (Icc q (exp 1)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => log x * (1/x-log x))
        (convex_Icc _ _) (T_cont pos) ?_ ?_
      · exact fun _ hx => (T_deriv (pos.trans_le (interior_subset hx).1)).hasDerivWithinAt
      · intro x hx
        have hx' : x ∈ Icc q (exp 1) := interior_subset hx
        exact mul_nonpos_of_nonneg_of_nonpos (log_nonneg (hq.1.trans hx'.1)) (sub_nonpos.mpr
          ((one_div_le_one_div_of_le pos hx'.1).trans (h.trans (log_le_log pos hx'.1))))
    have hl := anti (left_mem_Icc.mpr hq.2) (right_mem_Icc.mpr hq.2) hq.2
    apply lt_of_lt_of_le _ hl
    rw [T, log_exp]
    linarith only [exp_one_lt_d9]

theorem T_three : T 3 ≤ -0.4 := by
  rw [T]
  linarith only [sq_nonneg (log 3 - 1.2)]

theorem log_three : 1.08 < log 3 := by
  have h := log_le_sub_one_of_pos (div_pos (exp_pos 1) (by norm_num : (0:ℝ) < 3))
  rw [log_div (exp_pos 1).ne' (by norm_num),log_exp] at h
  linarith only [h, exp_one_lt_d9]

theorem correction_upper {q : ℝ} (hq : 0 < q) : log q / (6*q) < 0.062 := by
  have h := log_le_sub_one_of_pos (div_pos hq (exp_pos 1))
  rw [log_div hq.ne' (exp_pos 1).ne', log_exp] at h
  have hm : log q ≤ q / exp 1 := by linarith only [h]
  rw [div_lt_iff₀ (by positivity : 0 < 6*q)]
  apply lt_of_le_of_lt hm
  rw [div_lt_iff₀ (exp_pos 1)]
  nlinarith only [hq, mul_lt_mul_of_pos_left exp_one_gt_d9 hq]

/-- Intended specialization: D q = F_q''(0), z = 2(ζ(3)-1).
The error input is needed only on [1,e] and at 3. -/
structure Data (D : ℝ → ℝ) (z : ℝ) : Prop where
  zlo : 0.38 < z
  zhi : z < 0.42
  error : ∀ q ∈ Icc 1 (exp 1) ∪ ({3} : Set ℝ),
    |D q - (z + T q - log q / (6*q))| ≤ 1/30
  shift : ∀ q ∈ Ioo (0 : ℝ) 1, D q = D (q+1) + (log q)^2
  continuity : ContinuousOn D (Ici (exp 1))
  derivative : ∀ q > exp 1, deriv D q / 2 ≤ log q / q - (log q)^2 / 2

variable {D : ℝ → ℝ} {z : ℝ}

theorem sign_on_base (h : Data D z) {q : ℝ} (hq : q ∈ Icc 1 (exp 1)) : 0 < D q := by
  have hr := (abs_le.mp (h.error q (Or.inl hq))).1
  linarith only [hr, T_lower hq, correction_upper (zero_lt_one.trans_le hq.1), h.zlo]

theorem sign_up_to_e (h : Data D z) {q : ℝ} (hq : q ∈ Ioc 0 (exp 1)) : 0 < D q := by
  rcases le_or_gt 1 q with hl | hl
  · exact sign_on_base h ⟨hl,hq.2⟩
  rw [h.shift q ⟨hq.1, hl⟩]
  exact add_pos_of_pos_of_nonneg (sign_on_base h ⟨by linarith [hq.1],
    by linarith [exp_one_gt_two]⟩) (sq_nonneg _)

theorem sign_at_three (h : Data D z) : D 3 < 0 := by
  have hr := (abs_le.mp (h.error 3 (Or.inr rfl))).2
  linarith only [hr, T_three, log_three, h.zhi]

theorem decreasing_on_tail (h : Data D z) : StrictAntiOn D (Ici (exp 1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) h.continuity ?_
  rw [interior_Ici]
  intro q hq
  have hq' : exp 1 < q := hq
  have hq2 := exp_one_gt_two.trans hq'
  have hlog := log_lt_log (exp_pos 1) hq'
  rw [log_exp] at hlog
  have hp : 0 < log q := zero_lt_one.trans hlog
  have hlt : log q / q < log q / 2 := div_lt_div_of_pos_left hp (by norm_num) hq2
  nlinarith only [hlt, h.derivative q hq', mul_lt_mul_of_pos_left hlog hp]

/-- A single positive zero in (e,3) and a full sign classification including equality. -/
theorem curvature_threshold (h : Data D z) :
    ∃ Q ∈ Ioo (exp 1) 3, D Q = 0 ∧
      ∀ q > 0, (D q = 0 ↔ q = Q) ∧ (0 ≤ D q ↔ q ≤ Q) := by
  have he : 0 < D (exp 1) := sign_up_to_e h ⟨exp_pos _, le_rfl⟩
  obtain ⟨Q,hQ,hzero⟩ := intermediate_value_Ioo' exp_one_lt_three.le
    (h.continuity.mono (show Icc (exp 1) 3 ⊆ Ici (exp 1) from fun _ hx => hx.1))
      (show (0 : ℝ) ∈ Ioo (D 3) (D (exp 1)) from ⟨sign_at_three h, he⟩)
  refine ⟨Q,hQ,hzero,?_⟩
  intro q hq
  rcases lt_trichotomy q Q with hlt | heq | hgt
  · have hp : 0 < D q := by
      rcases le_total q (exp 1) with hle | hge
      · exact sign_up_to_e h ⟨hq,hle⟩
      · exact hzero.symm.trans_lt (decreasing_on_tail h hge hQ.1.le hlt)
    exact ⟨iff_of_false hp.ne' hlt.ne, iff_of_true hp.le hlt.le⟩
  · subst q
    simp [hzero]
  · have hn := (decreasing_on_tail h hQ.1.le (hQ.1.trans hgt).le hgt).trans_eq hzero
    exact ⟨iff_of_false hn.ne hgt.ne', iff_of_false hn.not_ge hgt.not_ge⟩

/- Parameter derivative control from the normally convergent discrepancy series.
   This uses an exact antiderivative rather than introducing a definite integral. -/
def kernel (x : ℝ) : ℝ := log x / x
def primitive (x : ℝ) : ℝ := (log x)^2 / 2
def errorTerm (q : ℝ) (j : ℕ) : ℝ :=
  kernel (q+j) - (primitive (q+j+1) - primitive (q+j))

private theorem kernel_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt kernel ((1-log x)/x^2) x := by
  unfold kernel
  convert (Real.hasDerivAt_log hx.ne').div (hasDerivAt_id' x) hx.ne' using 1
  field_simp

private theorem primitive_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt primitive (kernel x) x := by
  unfold primitive kernel
  convert ((Real.hasDerivAt_log hx.ne').fun_pow 2).div_const 2 using 1
  push_cast
  field_simp

theorem kernel_anti : AntitoneOn kernel (Ici (exp 1)) := by
  have hpos : ∀ x ∈ Ici (exp 1), 0 < x := fun x hx => (exp_pos 1).trans_le hx
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => (1-log x)/x^2)
    (convex_Ici _)
  · exact fun x hx => (kernel_deriv (hpos x hx)).continuousAt.continuousWithinAt
  · exact fun x hx => (kernel_deriv (hpos x (interior_subset hx))).hasDerivWithinAt
  · intro x hx
    have hlog := log_le_log (exp_pos 1) (show exp 1 ≤ x from interior_subset hx)
    rw [log_exp] at hlog
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog) (sq_nonneg _)

theorem primitive_step {x : ℝ} (hx : exp 1 ≤ x) :
    kernel (x+1) ≤ primitive (x+1) - primitive x := by
  have hpos := (exp_pos 1).trans_le hx
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope primitive kernel
    (show x < x+1 by linarith)
    (fun _ hy => (primitive_deriv (hpos.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun _ hy => primitive_deriv (hpos.trans hy.1))
  rw [add_sub_cancel_left, div_one] at he
  exact (kernel_anti (hx.trans hu.1.le) (hx.trans (hu.1.trans hu.2).le) hu.2.le).trans_eq he

theorem partial_error_le {q : ℝ} (hq : exp 1 ≤ q) (n : ℕ) :
    ∑ j ∈ Finset.range n, errorTerm q j ≤ kernel q - kernel (q+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := primitive_step (show exp 1 ≤ q + (n : ℝ) by
      exact hq.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    rw [Finset.sum_range_succ, errorTerm, Nat.cast_succ, ← add_assoc]
    linarith only [ih,h]

theorem error_series_le {q value : ℝ} (hq : exp 1 ≤ q)
    (hs : HasSum (errorTerm q) value) : value ≤ log q / q := by
  apply le_of_tendsto hs.tendsto_sum_nat
  filter_upwards with n
  apply (partial_error_le hq n).trans
  have hq1 : 1 ≤ q := by linarith [exp_one_gt_two]
  have hx : 1 ≤ q + (n : ℝ) := hq1.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact sub_le_self _ (div_nonneg (log_nonneg hx) (zero_le_one.trans hx))

/-- The only differential input here is the series identity in the paper. -/
theorem threshold_from_discrepancy
    (zlo : 0.38 < z) (zhi : z < 0.42)
    (herr : ∀ q ∈ Icc 1 (exp 1) ∪ ({3} : Set ℝ),
      |D q - (z + T q - log q / (6*q))| ≤ 1/30)
    (hshift : ∀ q ∈ Ioo (0 : ℝ) 1, D q = D (q+1) + (log q)^2)
    (hcont : ContinuousOn D (Ici (exp 1)))
    (hseries : ∀ q > exp 1,
      HasSum (errorTerm q) (deriv D q / 2 + (log q)^2 / 2)) :
    ∃ Q ∈ Ioo (exp 1) 3, D Q = 0 ∧
      ∀ q > 0, (D q = 0 ↔ q = Q) ∧ (0 ≤ D q ↔ q ≤ Q) := by
  apply curvature_threshold (z := z)
  refine ⟨zlo,zhi,herr,hshift,hcont,?_⟩
  intro q hq
  exact le_sub_iff_add_le.mpr (error_series_le hq.le (hseries q hq))

#print axioms T_lower
#print axioms curvature_threshold
#print axioms threshold_from_discrepancy
end GaoThreshold
