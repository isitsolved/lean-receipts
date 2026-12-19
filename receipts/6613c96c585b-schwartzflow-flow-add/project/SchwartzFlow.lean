import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Gaussian transported out of Schwartz space
Companion to the answer to MathOverflow 295752 (IIS-L-40680), question 2.
The coordinates here are (x, frequency of w, y, z) after the partial Fourier transform.
These checks address the explicit flow and the failure of Schwartz decay. The paper
handles the operator, its domain, partial Fourier transform and self-adjointness.
-/

noncomputable section
open Real MeasureTheory

namespace SchwartzFlow

abbrev Point := ℝ × ℝ × ℝ × ℝ

def rate (p : Point) : ℝ := p.1 ^ 2 * p.2.1 ^ 2

def flow (t : ℝ) (p : Point) : Point :=
  (p.1, p.2.1, Real.exp (t * rate p) * p.2.2.1, Real.exp (-(t * rate p)) * p.2.2.2)

theorem flow_zero (p : Point) : flow 0 p = p := by
  simp [flow]

theorem flow_add (s t : ℝ) (p : Point) :
    flow (s + t) p = flow s (flow t p) := by
  simp only [flow, rate, add_mul, neg_add, Real.exp_add, mul_assoc]

theorem inverse (t : ℝ) (p : Point) : flow (-t) (flow t p) = p := by
  rw [← flow_add, neg_add_cancel, flow_zero]

theorem factors (t : ℝ) (p : Point) :
    Real.exp (t * rate p) * Real.exp (-(t * rate p)) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

def gaussian (p : Point) : ℂ :=
  (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2)) : ℝ)

def transported (p : Point) : ℂ := gaussian (flow 2 p)

def sample (r : ℝ) : Point := (r, 1, 0, Real.exp (2 * r ^ 2))

theorem sample_flow (r : ℝ) : flow 2 (sample r) = (r, 1, 0, 1) := by
  simp [sample, flow, rate, Real.exp_neg, (Real.exp_pos _).ne']

/-- The z-weighted absolute value along the explicit curve. -/
theorem weighted_value (r : ℝ) :
    ‖(sample r).2.2.2‖ * ‖transported (sample r)‖ = Real.exp (r ^ 2 - 2) := by
  rw [transported, sample_flow]
  simp only [gaussian, sample, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  congr 1
  ring

/-- No bound on the first weighted supremum is possible. -/
theorem unbounded (B : ℝ) : ∃ p : Point, B < ‖p.2.2.2‖ * ‖transported p‖ := by
  refine ⟨sample (|B| + 2), ?_⟩
  rw [weighted_value]
  apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
  nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg |B|]

theorem no_schwartz : ¬ ∃ f : SchwartzMap Point ℂ, (fun p => f p) = transported := by
  rintro ⟨f, hf⟩
  obtain ⟨p, hp⟩ := unbounded (SchwartzMap.seminorm ℂ 1 0 f)
  have h₁ : ‖p.2.2.2‖ ≤ ‖p‖ :=
    (norm_snd_le p.2.2).trans ((norm_snd_le p.2).trans (norm_snd_le p))
  have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℂ f 1 p
  rw [pow_one] at h₂
  have he : f p = transported p := congrFun hf p
  rw [he] at h₂
  exact hp.not_ge ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans h₂)

theorem continuous_transport : Continuous transported := by
  unfold transported gaussian flow rate
  fun_prop

/-- Changing the output on a null set cannot repair it for any full-support measure. -/
theorem no_schwartz_ae (μ : Measure Point) [Measure.IsOpenPosMeasure μ] :
    ¬ ∃ f : SchwartzMap Point ℂ, (fun p => f p) =ᵐ[μ] transported := by
  rintro ⟨f, hf⟩
  exact no_schwartz ⟨f, Measure.eq_of_ae_eq hf f.continuous continuous_transport⟩

end SchwartzFlow

#print axioms SchwartzFlow.flow_add
#print axioms SchwartzFlow.factors
#print axioms SchwartzFlow.weighted_value
#print axioms SchwartzFlow.unbounded
#print axioms SchwartzFlow.no_schwartz
#print axioms SchwartzFlow.no_schwartz_ae
