import N18.Probes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination

/-!
# Parametrized great circles

The planes with normals (A,B,1) for rational A and B will suffice.
-/

namespace N18.Restriction
open Real
noncomputable section

def normalized (x y z : ℝ) (h : 0 < x^2+y^2+z^2) : Direction where
  x := x / √(x^2+y^2+z^2)
  y := y / √(x^2+y^2+z^2)
  z := z / √(x^2+y^2+z^2)
  unit := by
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, Real.sq_sqrt h.le]
    exact div_self h.ne'

theorem basis (A B : ℝ) : ∃ e f : Direction, dot e f = 0 ∧
    A*e.x+B*e.y+e.z = 0 ∧ A*f.x+B*f.y+f.z = 0 := by
  have h : 0 < (1:ℝ)^2 + 0^2 + (-A)^2 := by positivity
  have h' : 0 < (-A*B)^2 + (1+A^2)^2 + (-B)^2 := by positivity
  refine ⟨normalized 1 0 (-A) h, normalized (-A*B) (1+A^2) (-B) h', ?_, ?_, ?_⟩
  all_goals simp only [dot, normalized]; ring

def turn (e f : Direction) (he : dot e f = 0) (t : ℝ) : Direction where
  x := cos t * e.x + sin t * f.x
  y := cos t * e.y + sin t * f.y
  z := cos t * e.z + sin t * f.z
  unit := by
    unfold dot at he
    linear_combination
      cos t ^ 2 * e.unit + sin t ^ 2 * f.unit + 2 * cos t * sin t * he +
        sin_sq_add_cos_sq t

theorem turn_dot (e f : Direction) (he : dot e f = 0) (t r : ℝ) :
    dot (turn e f he t) (turn e f he r) = cos (t-r) := by
  have hh := he
  unfold dot at hh
  simp only [dot, turn, cos_sub]
  linear_combination
    cos t * cos r * e.unit + sin t * sin r * f.unit +
      (cos t * sin r + sin t * cos r) * hh

theorem circle (A B : ℝ) : ∃ v : ℝ → Direction,
    v π = (v 0).neg ∧ (∀ t r, 1-dot (v t) (v r) ≤ (t-r)^2) ∧
    ∀ t, A*(v t).x+B*(v t).y+(v t).z = 0 := by
  obtain ⟨e,f,he,ha,hb⟩ := basis A B
  refine ⟨turn e f he, ?_, ?_, ?_⟩
  · simp [turn, Direction.neg]
  · intro t r
    rw [turn_dot, show t-r = 2*((t-r)/2) by ring, cos_two_mul']
    nlinarith only [Real.sin_sq_le_sq (x := (t-r)/2),
      sin_sq_add_cos_sq ((t-r)/2), sq_nonneg (t-r)]
  · intro t
    simp only [turn]
    linear_combination cos t * ha + sin t * hb

end
end N18.Restriction

