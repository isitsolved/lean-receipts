import E19.Curved
import E19.RankOne

/-!
# Absolute separability with two arbitrary leading eigenvalues

`absolute_separable` is the full two-branch sufficient condition from
Unequal.md, including its changeover and endpoints. The vectors are allowed
to be arbitrary entangled eigenvectors of the two-qutrit system.
-/
noncomputable section
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

open Certificate

/-- Twice the amount of identity required by the certificate. -/
def threshold (s t : ℝ) : ℝ :=
  if 3*t ≤ Real.sqrt 2*s then s + slope*t
  else Real.sqrt (s^2+t^2+K*(s-t)^2)

theorem threshold_nonneg {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) : 0 ≤ threshold s t := by
  have hs := ht.trans hst
  have hm := improvement.2.1
  unfold threshold
  split <;> positivity

variable {x y : Sites → ℂ} {s t : ℝ}

/-- Interpolate the rank-one endpoint and the tangent point. -/
theorem linear_bound (h : OrthoPair x y) (ht : 0 ≤ t)
    (hline : 3*t ≤ Real.sqrt 2*s) :
    Separable (((s+slope*t)/2) • (1 : Joint Three Three) + spikes x y s t) := by
  let a := 3*Real.sqrt 2/2*t
  obtain ⟨hta,has,htan,hsplit⟩ := Certificate.split ht hline
  have ha : 0 ≤ a := ht.trans hta
  have hc : 0 ≤ (a+slope*t)/2 := by
    have hm := improvement.2.1
    positivity
  have hcurve := curved h ht hta hc (by
    change 4*((a+slope*t)/2)^2 = a^2+t^2+K*(a-t)^2
    linarith only [show a^2+t^2+K*(a-t)^2 = (a+slope*t)^2 from htan])
  have hfirst := (RankOne.sharp h.left).scale (sub_nonneg.mpr has)
  have hs := hfirst.add hcurve
  change Separable ((s-a) • ((1/2 : ℝ) • (1 : Joint Three Three) + outer x x) +
    (((a+slope*t)/2) • 1 + spikes x y a t)) at hs
  convert hs using 1
  unfold spikes
  module

/-- Matrix version before normalization, with the full identity budget. -/
theorem separable_threshold (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s) :
    Separable ((threshold s t / 2) • (1 : Joint Three Three) + spikes x y s t) := by
  unfold threshold
  split
  · exact linear_bound h ht ‹_›
  · apply curved h ht hst (by positivity)
    have hk := constant.1
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring

theorem separable_identity (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s)
    (hcert : threshold s t ≤ 2) : Separable ((1 : Joint Three Three) + spikes x y s t) := by
  have hr : 0 ≤ 1 - threshold s t / 2 := by linarith
  have hz := (separable_one (m := Three) (n := Three)).scale hr
  have hs := hz.add (separable_threshold h ht hst)
  rwa [← add_assoc, ← add_smul, sub_add_cancel, one_smul] at hs

theorem absolute_separable (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s)
    (hcert : threshold s t ≤ 2) : ASep (state x y s t) := by
  intro U
  rw [state_action x y s t U.property]
  have hs := ht.trans hst
  exact (separable_identity (h.map U.property) ht hst hcert).scale (by positivity)

/-- The normalized density matrix is absolutely separable and hence APPT. -/
theorem certified_density (h : OrthoPair x y) (ht : 0 ≤ t) (hst : t ≤ s)
    (hcert : threshold s t ≤ 2) :
    (state x y s t).PosSemidef ∧ (state x y s t).trace = 1 ∧
      ASep (state x y s t) ∧ APPT (state x y s t) := by
  have hd := state_density h (ht.trans hst) ht
  have ha := absolute_separable h ht hst hcert
  exact ⟨hd.1, hd.2, ha, necessary ha⟩

end E19
