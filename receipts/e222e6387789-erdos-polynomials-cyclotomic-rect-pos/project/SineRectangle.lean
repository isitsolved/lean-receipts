import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace ErdosPolynomial
open Real Finset

noncomputable def sineRow (b : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range b, sin ((j+1:ℕ)*x)

theorem row_telescopes (b : ℕ) (x : ℝ) :
    2 * sin (x/2) * sineRow b x = cos (x/2) - cos ((b+1/2:ℝ)*x) := by
  induction b with
  | zero => simp [sineRow]; ring_nf
  | succ b ih =>
    have shift : 2 * sin (x/2) * sin (((b:ℝ)+1)*x) =
        cos (((b:ℝ)+1/2)*x) - cos (((b:ℝ)+1+1/2)*x) := by
      rw [Real.cos_sub_cos]
      ring_nf
      rw [show x * (-1/2) = -(x * (1/2)) by ring, sin_neg]
      ring
    simp only [sineRow, sum_range_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith [mul_add (2 * sin (x/2)) (∑ j ∈ range b, sin ((j+1:ℕ)*x)) (sin (((b:ℝ)+1)*x))]

noncomputable def cost (x t : ℝ) : ℝ := (cos (x/2) / sin (x/2)) * (1-cos t)

theorem row_identity (b : ℕ) (x : ℝ) (nz : sin (x/2) ≠ 0) :
    2*sineRow b x = cost x (b*x) + sin (b*x) := by
  have h := row_telescopes b x
  rw [show ((b:ℝ)+1/2)*x=(b:ℝ)*x+x/2 by ring,cos_add] at h
  unfold cost
  field_simp [nz]
  rw [mul_comm x (b : ℝ)]
  nlinarith
end ErdosPolynomial
