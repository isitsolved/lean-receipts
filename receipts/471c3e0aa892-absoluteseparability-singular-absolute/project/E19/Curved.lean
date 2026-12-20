import E19.Arrange
import E19.Decomposition
import E19.States

/-!
# Universal curved bound for the rank-two perturbation

The only input about the directions is their orthonormality. The
conclusion is separability in the original coordinates.
-/
noncomputable section
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

open Pencil Certificate

/-- No choice of a singular vector or local frame is required as input. -/
theorem factors_separable {A B : Mat Three} {s t c : ℝ} (hm : Moments (joint A B) s t)
    (hst : t ≤ s) (hc : 0 < c) (hc2 : 4*c^2 = s^2+t^2+K*(s-t)^2) :
    Separable (c • (1 : Joint Three Three) + joint A B) := by
  obtain ⟨U,V,X,Y,a,hu,hv,h,he⟩ := arrange A B
  have hm' := hm.conjugate (local_unitary hu hv)
  rw [← he] at hm'
  have hs := h.separable hm' hst hc hc2
  rw [he] at hs
  exact undo hu hv hs

theorem weighted_columns {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Sites → ℂ) :
    joint (shape (Real.sqrt s • x)) (shape (Real.sqrt t • y)) = spikes x y s t := by
  rw [joint_outer, flat_shape, flat_shape, outer_square, outer_square,
    Real.sq_sqrt hs, Real.sq_sqrt ht, spikes]

theorem curved {x y : Sites → ℂ} (h : OrthoPair x y) {s t c : ℝ}
    (ht : 0 ≤ t) (hst : t ≤ s) (hc : 0 ≤ c)
    (hc2 : 4*c^2 = s^2+t^2+K*(s-t)^2) :
    Separable (c • (1 : Joint Three Three) + spikes x y s t) := by
  rcases hc.eq_or_lt with hzero|hpos
  · subst c
    have hn := mul_nonneg constant.1.le (sq_nonneg (s-t))
    have hs : s = 0 := by nlinarith only [hc2, hn, sq_nonneg t]
    have ht' : t = 0 := by linarith only [hs,hst,ht]
    rw [hs, ht', spikes_zero, zero_smul, add_zero]
    exact Separable.zero
  · rw [← weighted_columns (ht.trans hst) ht]
    apply factors_separable _ hst hpos hc2
    rw [weighted_columns (ht.trans hst) ht]
    exact h.moments s t

end E19
