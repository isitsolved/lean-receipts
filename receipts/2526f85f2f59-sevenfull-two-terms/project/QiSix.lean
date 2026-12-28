import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The sixth conjecture in F. Qi, arXiv:2512.15797v4

We treat every q ≥ 56 for n = 0 in equations (53) and (54)
of F. Qi, Mathematics 13 (2025), article 223. The normalized remainder
is defined from the real inverse sine, with value 1 at the origin.
The finite derivative tables below are checked using the Leibniz rule.
-/

open Filter
open scoped Topology ContDiff

noncomputable section
namespace QiSix

set_option maxHeartbeats 2000000

/-- Qi's remainder at order n = 0. The first omitted coefficient is q/6. -/
def remainder (q : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else 6 * ((Real.arcsin x / x)^q - 1) / ((q : ℝ) * x^2)

private def J (n : ℕ) (f : ℝ → ℝ) : ℝ := iteratedDeriv n f 0

private theorem J0 (f : ℝ → ℝ) : J 0 f = f 0 := by simp [J]

private theorem Jder (n : ℕ) (f : ℝ → ℝ) :
    J n (deriv f) = J (n+1) f := by
  simp only [J, iteratedDeriv_succ']

private theorem Jmul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    J n (fun x => f x * g x) =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * J i f * J (n-i) g :=
  iteratedDeriv_fun_mul (n := n) hf.contDiffAt hg.contDiffAt

private theorem Jx {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    J (n+1) (fun x => x * f x) = ((n : ℝ)+1) * J n f := by
  rw [Jmul (f := fun x => x) analyticAt_id hf, Finset.sum_eq_single_of_mem 1
    (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos n)))]
  · simp [J, iteratedDeriv_fun_id_zero]
  · intro b _ h
    simp [J, iteratedDeriv_fun_id_zero, h]

private theorem slopeAnalytic {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

private theorem Jslope {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    J n (dslope f 0) = J (n+1) f / ((n : ℝ)+1) := by
  have eq : (fun x : ℝ => f 0 + x * dslope f 0 x) = f := by
    funext x
    have h := sub_smul_dslope f 0 x
    rw [sub_zero, smul_eq_mul] at h
    rw [h]
    ring
  have h : J (n+1) f = J (n+1) (fun x => x * dslope f 0 x) := by
    calc
      _ = J (n+1) (fun x => f 0 + x * dslope f 0 x) := congrArg (J (n+1)) eq.symm
      _ = _ := iteratedDeriv_const_add (Nat.succ_pos n) (f 0)
  rw [h, Jx (slopeAnalytic hf), mul_div_cancel_left₀ _ (by positivity)]

private def S : ℝ → ℝ := deriv Real.arcsin
private def A : ℝ → ℝ := dslope Real.arcsin 0
private theorem arcsinAn : AnalyticAt ℝ Real.arcsin 0 :=
  (Real.contDiffAt_arcsin (n := ω) (by norm_num) (by norm_num)).analyticAt
private theorem sAn : AnalyticAt ℝ S 0 := arcsinAn.deriv
private theorem aAn : AnalyticAt ℝ A 0 := slopeAnalytic arcsinAn
private theorem sZero : S 0 = 1 := by
  simp [S, Real.deriv_arcsin]

private theorem aZero : A 0 = 1 := by
  rw [A, dslope_same]
  exact sZero

/- The identity S² = 1 + x² S² gives the even factorials without invoking
   a Taylor-series theorem about inverse trigonometric functions. -/
private theorem sSqStep (n : ℕ) :
    J (n+1) (fun x => S x * S x) =
      ((n : ℝ)+1) * J n (fun x => x * (S x * S x)) := by
  have he : (fun x => S x * S x) =ᶠ[𝓝 (0 : ℝ)]
      (fun x => 1 + x * (x * (S x * S x))) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx' : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
    have e : (1-x^2) * (S x * S x) = 1 := by
      simp only [S, Real.deriv_arcsin]
      field_simp
      exact (Real.sq_sqrt hx'.le).symm
    linarith only [e]
  calc
    _ = J (n+1) (fun x => 1 + x * (x * (S x * S x))) := he.iteratedDeriv_eq _
    _ = J (n+1) (fun x => x * (x * (S x * S x))) :=
      iteratedDeriv_const_add (Nat.succ_pos n) (1 : ℝ)
    _ = _ := Jx (analyticAt_id.mul (sAn.mul sAn)) n

private theorem sSq (n : ℕ) :
    J (n+2) (fun x => S x * S x) =
      ((n : ℝ)+2) * (n+1) * J n (fun x => S x * S x) := by
  rw [sSqStep (n+1), Jx (f := fun x => S x * S x) (sAn.mul sAn)]
  push_cast
  ring

private theorem aFormula (n : ℕ) : J n A = J n S / ((n : ℝ)+1) := by
  rw [A, Jslope arcsinAn]
  simp only [S, Jder]

private theorem sSqZero : J 0 (fun x => S x * S x) = 1 := by
  simp only [J0, sZero, one_mul]

private theorem sSqOne : J 1 (fun x => S x * S x) = 0 := by
  simpa only [J0, zero_mul, mul_zero] using sSqStep 0

private theorem jS0 : J 0 S = 1 := (J0 S).trans sZero

-- Finite derivative evaluations

private theorem jS1 : J 1 S = 0 := by
  have h := Jmul sAn sAn 1
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0] at h
  linarith only [h]

private theorem jS2 : J 2 S = 1 := by
  have h := Jmul sAn sAn 2
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1] at h
  linarith only [h]

private theorem jS3 : J 3 S = 0 := by
  have h := Jmul sAn sAn 3
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1, jS2] at h
  linarith only [h]

private theorem jS4 : J 4 S = 9 := by
  have h := Jmul sAn sAn 4
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1, jS2, jS3] at h
  linarith only [h]

private theorem jS5 : J 5 S = 0 := by
  have h := Jmul sAn sAn 5
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1, jS2, jS3, jS4] at h
  linarith only [h]

private theorem jS6 : J 6 S = 225 := by
  have h := Jmul sAn sAn 6
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1, jS2, jS3, jS4, jS5] at h
  linarith only [h]

private theorem jS7 : J 7 S = 0 := by
  have h := Jmul sAn sAn 7
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1, jS2, jS3, jS4, jS5, jS6] at h
  linarith only [h]

private theorem jS8 : J 8 S = 11025 := by
  have h := Jmul sAn sAn 8
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1, jS2, jS3, jS4, jS5, jS6, jS7] at h
  linarith only [h]

private theorem jS9 : J 9 S = 0 := by
  have h := Jmul sAn sAn 9
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1, jS2, jS3, jS4, jS5, jS6, jS7, jS8] at h
  linarith only [h]

private theorem jS10 : J 10 S = 893025 := by
  have h := Jmul sAn sAn 10
  norm_num [sSq, sSqOne, sSqZero, Finset.sum_range_succ, Nat.choose, jS0, jS1, jS2, jS3, jS4, jS5, jS6, jS7, jS8, jS9] at h
  linarith only [h]

private theorem jA0 : J 0 A = 1 := by
  rw [aFormula, jS0]
  norm_num

private theorem jA1 : J 1 A = 0 := by
  rw [aFormula, jS1]
  norm_num

private theorem jA2 : J 2 A = 1/3 := by
  rw [aFormula, jS2]
  norm_num

private theorem jA3 : J 3 A = 0 := by
  rw [aFormula, jS3]
  norm_num

private theorem jA4 : J 4 A = 9/5 := by
  rw [aFormula, jS4]
  norm_num

private theorem jA5 : J 5 A = 0 := by
  rw [aFormula, jS5]
  norm_num

private theorem jA6 : J 6 A = 225/7 := by
  rw [aFormula, jS6]
  norm_num

private theorem jA7 : J 7 A = 0 := by
  rw [aFormula, jS7]
  norm_num

private theorem jA8 : J 8 A = 1225 := by
  rw [aFormula, jS8]
  norm_num

private theorem jA9 : J 9 A = 0 := by
  rw [aFormula, jS9]
  norm_num

private theorem jA10 : J 10 A = 893025/11 := by
  rw [aFormula, jS10]
  norm_num


private def P (q : ℕ) (x : ℝ) := A x ^ q
private def R (q : ℕ) (x : ℝ) := (6 / (q : ℝ)) * dslope (dslope (P q) 0) 0 x
private def L (q : ℕ) (x : ℝ) := Real.log (R q x)

private theorem pAn (q : ℕ) : AnalyticAt ℝ (P q) 0 := aAn.pow q
private theorem rAn (q : ℕ) : AnalyticAt ℝ (R q) 0 :=
  (analyticAt_const (v := 6 / (q : ℝ))).mul (slopeAnalytic (slopeAnalytic (pAn q)))
private theorem pZero (q : ℕ) : P q 0 = 1 := by simp [P, aZero]
private theorem jP0 (q : ℕ) : J 0 (P q) = 1 := (J0 _).trans (pZero q)

variable {q : ℕ}

/- Differential equation A P' = q A' P. -/
private theorem pFormula (hq : 0 < q) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * J i A * J (n-i+1) (P q)) =
     (q : ℝ) * ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * J (i+1) A * J (n-i) (P q) := by
  have he : (fun x => A x * deriv (P q) x) =ᶠ[𝓝 (0 : ℝ)]
      (fun x => (q : ℝ) * (deriv A x * P q x)) := by
    filter_upwards [aAn.eventually_analyticAt] with x hx
    have hd : deriv (P q) x = (q : ℝ) * A x ^ (q-1) * deriv A x :=
      (hx.differentiableAt.hasDerivAt.fun_pow q).deriv
    have hp : P q x = A x ^ (q-1) * A x := by
      rw [P, ← pow_succ, Nat.sub_add_cancel hq]
    rw [hd, hp]
    ring
  have h : J n (fun x => A x * deriv (P q) x) =
      (q : ℝ) * J n (fun x => deriv A x * P q x) :=
    (he.iteratedDeriv_eq n).trans
      (iteratedDeriv_const_mul (n := n) (aAn.deriv.mul (pAn q)).contDiffAt (q : ℝ))
  rw [Jmul aAn (pAn q).deriv, Jmul aAn.deriv (pAn q)] at h
  simpa only [Jder] using h

private theorem rFormula (q n : ℕ) :
    J n (R q) = 6/(q : ℝ) * (J (n+2) (P q) / ((n : ℝ)+2) / ((n : ℝ)+1)) := by
  have h : J n (R q) = 6/(q : ℝ) * J n (dslope (dslope (P q) 0) 0) :=
    iteratedDeriv_const_mul (n := n) (slopeAnalytic (slopeAnalytic (pAn q))).contDiffAt _
  rw [h, Jslope (slopeAnalytic (pAn q)), Jslope (pAn q)]
  push_cast
  ring

private theorem jP1 (hq : 0 < q) : J 1 (P q) = 0 := by
  have h := pFormula hq 0
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jP0] at h
  linear_combination h

private theorem jP2 (hq : 0 < q) : J 2 (P q) = (q : ℝ)/3 := by
  have h := pFormula hq 1
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jP0, jP1 hq] at h
  linear_combination h

/-- The quotient extended at zero. -/
def power (q : ℕ) (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.arcsin x / x)^q

private theorem power_eq (q : ℕ) : power q = P q := by
  funext x
  by_cases hx : x = 0
  · subst x
    simp [power, pZero]
  simp [power, P, A, dslope_of_ne _ hx, slope_def_field, hx]

/-- Constant, linear and quadratic coefficients of the original power. -/
theorem normalization (hq : 0 < q) :
    power q 0 = 1 ∧ deriv (power q) 0 = 0 ∧
    iteratedDeriv 2 (power q) 0 / 2 = (q : ℝ) / 6 := by
  rw [power_eq]
  refine ⟨pZero q, ?_, ?_⟩
  · rw [← iteratedDeriv_one]
    exact jP1 hq
  · change J 2 (P q) / 2 = _
    rw [jP2 hq]
    ring

private theorem jP3 (hq : 0 < q) : J 3 (P q) = 0 := by
  have h := pFormula hq 2
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jA3, jP0, jP1 hq, jP2 hq] at h
  linear_combination h

private theorem jP4 (hq : 0 < q) : J 4 (P q) = (q : ℝ)*(5*(q : ℝ) + 22)/15 := by
  have h := pFormula hq 3
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jA3, jA4, jP0, jP1 hq, jP2 hq, jP3 hq] at h
  linear_combination h

private theorem jP5 (hq : 0 < q) : J 5 (P q) = 0 := by
  have h := pFormula hq 4
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jA3, jA4, jA5, jP0, jP1 hq, jP2 hq, jP3 hq, jP4 hq] at h
  linear_combination h

private theorem jP6 (hq : 0 < q) : J 6 (P q) = (q : ℝ)*(35*(q : ℝ)^2 + 462*(q : ℝ) + 1528)/63 := by
  have h := pFormula hq 5
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jA3, jA4, jA5, jA6, jP0, jP1 hq, jP2 hq, jP3 hq, jP4 hq, jP5 hq] at h
  linear_combination h

private theorem jP7 (hq : 0 < q) : J 7 (P q) = 0 := by
  have h := pFormula hq 6
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jA3, jA4, jA5, jA6, jA7, jP0, jP1 hq, jP2 hq, jP3 hq, jP4 hq, jP5 hq, jP6 hq] at h
  linear_combination h

private theorem jP8 (hq : 0 < q) : J 8 (P q) = (q : ℝ)*(5*(q : ℝ) + 44)*(35*(q : ℝ)^2 + 616*(q : ℝ) + 2724)/135 := by
  have h := pFormula hq 7
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jA3, jA4, jA5, jA6, jA7, jA8, jP0, jP1 hq, jP2 hq, jP3 hq, jP4 hq, jP5 hq, jP6 hq, jP7 hq] at h
  linear_combination h

private theorem jP9 (hq : 0 < q) : J 9 (P q) = 0 := by
  have h := pFormula hq 8
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jA3, jA4, jA5, jA6, jA7, jA8, jA9, jP0, jP1 hq, jP2 hq, jP3 hq, jP4 hq, jP5 hq, jP6 hq, jP7 hq, jP8 hq] at h
  linear_combination h

private theorem jP10 (hq : 0 < q) : J 10 (P q) = (q : ℝ)*(385*(q : ℝ)^4 + 16940*(q : ℝ)^3 + 279884*(q : ℝ)^2 + 2057968*(q : ℝ) + 5682048)/99 := by
  have h := pFormula hq 9
  norm_num [Finset.sum_range_succ, Nat.choose, jA0, jA1, jA2, jA3, jA4, jA5, jA6, jA7, jA8, jA9, jA10, jP0, jP1 hq, jP2 hq, jP3 hq, jP4 hq, jP5 hq, jP6 hq, jP7 hq, jP8 hq, jP9 hq] at h
  linear_combination h

private theorem jR0 (hq : 0 < q) : J 0 (R q) = 1 := by
  rw [rFormula, show (0 : ℕ) + 2 = 2 by rfl, jP2 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem jR1 (hq : 0 < q) : J 1 (R q) = 0 := by
  rw [rFormula, show (1 : ℕ) + 2 = 3 by rfl, jP3 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem jR2 (hq : 0 < q) : J 2 (R q) = (5*(q : ℝ) + 22)/30 := by
  rw [rFormula, show (2 : ℕ) + 2 = 4 by rfl, jP4 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem jR3 (hq : 0 < q) : J 3 (R q) = 0 := by
  rw [rFormula, show (3 : ℕ) + 2 = 5 by rfl, jP5 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem jR4 (hq : 0 < q) : J 4 (R q) = (35*(q : ℝ)^2 + 462*(q : ℝ) + 1528)/315 := by
  rw [rFormula, show (4 : ℕ) + 2 = 6 by rfl, jP6 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem jR5 (hq : 0 < q) : J 5 (R q) = 0 := by
  rw [rFormula, show (5 : ℕ) + 2 = 7 by rfl, jP7 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem jR6 (hq : 0 < q) : J 6 (R q) = (5*(q : ℝ) + 44)*(35*(q : ℝ)^2 + 616*(q : ℝ) + 2724)/1260 := by
  rw [rFormula, show (6 : ℕ) + 2 = 8 by rfl, jP8 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem jR7 (hq : 0 < q) : J 7 (R q) = 0 := by
  rw [rFormula, show (7 : ℕ) + 2 = 9 by rfl, jP9 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem jR8 (hq : 0 < q) : J 8 (R q) = (385*(q : ℝ)^4 + 16940*(q : ℝ)^3 + 279884*(q : ℝ)^2 + 2057968*(q : ℝ) + 5682048)/1485 := by
  rw [rFormula, show (8 : ℕ) + 2 = 10 by rfl, jP10 hq]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem rZero (hq : 0 < q) : R q 0 = 1 := (J0 _).symm.trans (jR0 hq)

private theorem rExact (hq : 0 < q) : remainder q = R q := by
  funext x
  by_cases hx : x = 0
  · subst x
    simp [remainder, rZero hq]
  have h1 : dslope (P q) 0 0 = 0 := by
    rw [dslope_same, ← iteratedDeriv_one]
    exact jP1 hq
  simp only [remainder, if_neg hx, R, dslope_of_ne _ hx, slope_def_field,
    sub_zero, h1, pZero]
  simp only [P, A, dslope_of_ne _ hx, slope_def_field, sub_zero, Real.arcsin_zero]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  field_simp

private theorem lAn (hq : 0 < q) : AnalyticAt ℝ (L q) 0 := by
  exact (((rAn q).contDiffAt (n := ω)).log (by rw [rZero hq]; norm_num)).analyticAt

private theorem lFormula (hq : 0 < q) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * J i (R q) * J (n-i+1) (L q)) =
      J (n+1) (R q) := by
  have he : (fun x => R q x * deriv (L q) x) =ᶠ[𝓝 (0 : ℝ)] deriv (R q) := by
    filter_upwards [(rAn q).eventually_analyticAt, (rAn q).continuousAt.eventually_ne
      (show R q 0 ≠ 0 by rw [rZero hq]; norm_num)] with x hx hn
    unfold L
    rw [deriv.log hx.differentiableAt hn, mul_div_cancel₀ _ hn]
  have h : J n (fun x => R q x * deriv (L q) x) = J n (deriv (R q)) := he.iteratedDeriv_eq n
  rw [Jmul (rAn q) (lAn hq).deriv] at h
  simpa only [Jder] using h

private theorem jL1 (hq : 0 < q) : J 1 (L q) = 0 := by
  have h := lFormula hq 0
  norm_num [Finset.sum_range_succ, Nat.choose, jR0 hq, jR1 hq] at h
  linear_combination h

private theorem jL2 (hq : 0 < q) : J 2 (L q) = (5*(q : ℝ) + 22)/30 := by
  have h := lFormula hq 1
  norm_num [Finset.sum_range_succ, Nat.choose, jR0 hq, jR1 hq, jR2 hq, jL1 hq] at h
  linear_combination h

private theorem jL3 (hq : 0 < q) : J 3 (L q) = 0 := by
  have h := lFormula hq 2
  norm_num [Finset.sum_range_succ, Nat.choose, jR0 hq, jR1 hq, jR2 hq, jR3 hq, jL1 hq, jL2 hq] at h
  linear_combination h

private theorem jL4 (hq : 0 < q) : J 4 (L q) = (175*(q : ℝ)^2 + 4620*(q : ℝ) + 20396)/6300 := by
  have h := lFormula hq 3
  norm_num [Finset.sum_range_succ, Nat.choose, jR0 hq, jR1 hq, jR2 hq, jR3 hq, jR4 hq, jL1 hq, jL2 hq, jL3 hq] at h
  linear_combination h

private theorem jL5 (hq : 0 < q) : J 5 (L q) = 0 := by
  have h := lFormula hq 4
  norm_num [Finset.sum_range_succ, Nat.choose, jR0 hq, jR1 hq, jR2 hq, jR3 hq, jR4 hq, jR5 hq, jL1 hq, jL2 hq, jL3 hq, jL4 hq] at h
  linear_combination h

private theorem jL6 (hq : 0 < q) : J 6 (L q) = (5*(q : ℝ) + 66)*(385*(q : ℝ) + 2558)/3150 := by
  have h := lFormula hq 5
  norm_num [Finset.sum_range_succ, Nat.choose, jR0 hq, jR1 hq, jR2 hq, jR3 hq, jR4 hq, jR5 hq, jR6 hq, jL1 hq, jL2 hq, jL3 hq, jL4 hq, jL5 hq] at h
  linear_combination h

private theorem jL7 (hq : 0 < q) : J 7 (L q) = 0 := by
  have h := lFormula hq 6
  norm_num [Finset.sum_range_succ, Nat.choose, jR0 hq, jR1 hq, jR2 hq, jR3 hq, jR4 hq, jR5 hq, jR6 hq, jR7 hq, jL1 hq, jL2 hq, jL3 hq, jL4 hq, jL5 hq, jL6 hq] at h
  linear_combination h

private theorem jL8 (hq : 0 < q) : J 8 (L q) = -(67375*(q : ℝ)^4 - 156787400*(q : ℝ)^2 - 2768673600*(q : ℝ) - 12242997584)/6237000 := by
  have h := lFormula hq 7
  norm_num [Finset.sum_range_succ, Nat.choose, jR0 hq, jR1 hq, jR2 hq, jR3 hq, jR4 hq, jR5 hq, jR6 hq, jR7 hq, jR8 hq, jL1 hq, jL2 hq, jL3 hq, jL4 hq, jL5 hq, jL6 hq, jL7 hq] at h
  linear_combination h

def quartic (u : ℝ) := 67375*u^4 - 156787400*u^2 - 2768673600*u - 12242997584

/-- Exact value before taking the sign. -/
theorem eighth_formula (hq : 0 < q) :
    iteratedDeriv 8 (fun x => Real.log (remainder q x)) 0 =
      40320 * (-quartic q / 251475840000) := by
  rw [rExact hq]
  change J 8 (L q) = _
  rw [jL8 hq, quartic]
  ring

theorem quartic_pos {u : ℝ} (hu : 56 ≤ u) : 0 < quartic u := by
  let t := u - 56
  have ht : 0 ≤ t := sub_nonneg.mpr hu
  have he : quartic u = 67375*t^4 + 15092000*t^3 + 1110940600*t^2 + 26999649600*t + 3625162416 := by unfold quartic t; ring
  rw [he]
  positivity

theorem eighth_negative (hq : 56 ≤ q) :
    iteratedDeriv 8 (fun x => Real.log (remainder q x)) 0 < 0 := by
  rw [eighth_formula (by omega)]
  have hp : 0 < quartic q := quartic_pos (by exact_mod_cast hq)
  exact mul_neg_of_pos_of_neg (by norm_num) (div_neg_of_neg_of_pos (neg_neg_of_pos hp) (by norm_num))

theorem negative_near (hq : 56 ≤ q) :
    ∀ᶠ x in 𝓝 (0 : ℝ), iteratedDeriv 8 (fun t => Real.log (remainder q t)) x < 0 := by
  have hq' : 0 < q := by omega
  have hc : ContinuousAt (iteratedDeriv 8 (fun t => Real.log (remainder q t))) 0 := by
    rw [rExact hq', iteratedDeriv_eq_iterate]
    exact ((lAn hq').iterated_deriv 8).continuousAt
  exact hc.eventually (gt_mem_nhds (eighth_negative hq))

theorem eighth_derivative :
    iteratedDeriv 8 (fun x => Real.log (remainder 56 x)) 0 =
      40320 * (-25174739 / 1746360000 : ℝ) := by
  rw [eighth_formula (by norm_num), quartic]
  norm_num

theorem eighth_derivative_negative :
    iteratedDeriv 8 (fun x => Real.log (remainder 56 x)) 0 < 0 :=
  eighth_negative le_rfl

theorem negative_near_zero :
    ∀ᶠ x in 𝓝 (0 : ℝ), iteratedDeriv 8 (fun t => Real.log (remainder 56 t)) x < 0 :=
  negative_near le_rfl

#print axioms normalization
#print axioms eighth_formula
#print axioms negative_near

theorem negative_in_open_unit :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 8 (fun t => Real.log (remainder 56 t)) x < 0 := by
  have h := negative_near_zero.filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).and h).exists

/-- Even for n = 0, positive integer powers do not all have the claimed sign property. -/
theorem sixth_conjecture_fails_at_order_zero :
    ¬ ∀ q : ℕ, 0 < q → ∀ k : ℕ, 0 < k → ∀ x ∈ Set.Ico (0 : ℝ) 1,
      0 ≤ iteratedDeriv k (fun t => Real.log (remainder q t)) x := by
  intro h
  exact eighth_derivative_negative.not_ge
    (h 56 (by norm_num) 8 (by norm_num) 0 ⟨le_rfl, zero_lt_one⟩)

#print axioms eighth_derivative
#print axioms negative_in_open_unit
#print axioms sixth_conjecture_fails_at_order_zero
end QiSix
