import E19.Universal
import E19.Complement
import E19.Band
import Mathlib.Tactic.Module

/-!
# Absolute separability under mixing and spectral decomposition
-/
noncomputable section
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X Y : Joint m n}

theorem ASep.add (hx : ASep X) (hy : ASep Y) : ASep (X+Y) := by
  intro U
  rw [Matrix.mul_add, Matrix.add_mul]
  exact (hx U).add (hy U)

theorem ASep.scale (hx : ASep X) {r : ℝ} (hr : 0 ≤ r) : ASep (r • X) := by
  intro U
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact (hx U).scale hr

theorem ASep.conjugate (hx : ASep X) {V : Joint m n} (hv : V ∈ unitaryGroup (m×n) ℂ) :
    ASep (V*X*Vᴴ) := by
  intro U
  have h := hx (U * ⟨V,hv⟩)
  change Separable ((U.val * V) * X * (U.val * V)ᴴ) at h
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using h

theorem absolute_one : ASep (1 : Joint m n) := by
  intro U
  rw [Matrix.mul_one, Frames.right U.property]
  exact separable_one

theorem absolute_complement {z : Sites → ℂ} (hz : star z ⬝ᵥ z = 1) :
    ASep ((1 : Joint Three Three) - outer z z) := by
  intro U
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Frames.right U.property, map_outer]
  exact RankOne.complement ((dot_unitary U.property z z).trans hz)

theorem absolute_threshold {x y : Sites → ℂ} (h : OrthoPair x y)
    {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) :
    ASep ((threshold s t / 2) • (1 : Joint Three Three) + spikes x y s t) := by
  intro U
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Frames.right U.property, spikes_action]
  exact separable_threshold (h.map U.property) ht hst

theorem absolute_mixture {x y z : Sites → ℂ} (h : OrthoPair x y) (hz : star z ⬝ᵥ z = 1)
    {s t a b r : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) (hb : 0 ≤ b) (hr : 0 ≤ r)
    {M : Joint Three Three} (hp : M.PosSemidef) (hu : M ≤ r • 1)
    (hc : threshold s t / 2 + r ≤ a) :
    ASep (a • (1 : Joint Three Three) + spikes x y s t +
      b • (1-outer z z) + M) := by
  have h₁ := (absolute_complement hz).scale hb
  have h₂ := Band.absolute hp hu hr
  have h₃ := absolute_threshold h ht hst
  have h₄ := (absolute_one (m := Three) (n := Three)).scale (sub_nonneg.mpr hc)
  convert ((h₃.add h₁).add h₂).add h₄ using 1
  module

end E19
