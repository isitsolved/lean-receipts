import E19.Factors

/-!
# Two pure directions with independent weights

`OrthoPair` uses the ordinary conjugate dot product. The state on two
qutrits is the trace-one normalization of the identity plus `spikes`.
-/
noncomputable section
namespace E19
open Matrix Frames Factors
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker

abbrev Sites := Three × Three

variable {n : Type} [Fintype n]

structure OrthoPair (x y : n → ℂ) : Prop where
  left : star x ⬝ᵥ x = 1
  right : star y ⬝ᵥ y = 1
  perp : star x ⬝ᵥ y = 0

def spikes (x y : n → ℂ) (s t : ℝ) : Mat n := s • outer x x + t • outer y y

def state (x y : Sites → ℂ) (s t : ℝ) : Joint Three Three :=
  (9+s+t)⁻¹ • ((1 : Joint Three Three) + spikes x y s t)

theorem dot_weight (x : n → ℂ) : star x ⬝ᵥ x = (weight x : ℂ) := by
  rw [weight_cast]
  rfl

theorem dot_unitary [DecidableEq n] {U : Mat n} (hu : U ∈ unitaryGroup n ℂ) (x y : n → ℂ) :
    star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, Frames.left hu, one_mulVec]

theorem outer_mul (x y z w : n → ℂ) :
    outer x y * outer z w = (star y ⬝ᵥ z) • outer x w := by
  unfold outer
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp

theorem outer_trace (x y : n → ℂ) : (outer x y).trace = star y ⬝ᵥ x := by
  rw [outer, trace_vecMulVec, dotProduct_comm]

omit [Fintype n] in
theorem spikes_zero (x y : n → ℂ) : spikes x y 0 0 = 0 := by simp [spikes]

theorem spikes_action (x y : n → ℂ) (s t : ℝ) (U : Mat n) :
    U * spikes x y s t * Uᴴ = spikes (U *ᵥ x) (U *ᵥ y) s t := by
  simp only [spikes, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    map_outer]

variable {x y : n → ℂ}

theorem OrthoPair.symm (h : OrthoPair x y) : OrthoPair y x := by
  exact ⟨h.right, h.left, by rw [star_dotProduct, h.perp, star_zero]⟩

theorem OrthoPair.map [DecidableEq n] (h : OrthoPair x y) {U : Mat n}
    (hu : U ∈ unitaryGroup n ℂ) : OrthoPair (U *ᵥ x) (U *ᵥ y) :=
  ⟨(dot_unitary hu x x).trans h.left, (dot_unitary hu y y).trans h.right,
    (dot_unitary hu x y).trans h.perp⟩

theorem OrthoPair.gram (h : OrthoPair x y) : (cols x y)ᴴ * cols x y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, conjTranspose_apply, cols, Matrix.of_apply,
      if_true, Matrix.one_apply]
  · exact h.left
  · exact h.perp
  · exact h.symm.perp
  · exact h.right

theorem OrthoPair.trace (h : OrthoPair x y) (s t : ℝ) :
    (spikes x y s t).trace = ((s+t : ℝ) : ℂ) := by
  simp [spikes, trace_add, trace_smul, outer_trace, h.left, h.right, Complex.real_smul]

theorem OrthoPair.moments (h : OrthoPair x y) (s t : ℝ) : Moments (spikes x y s t) s t := by
  have he : spikes x y s t * spikes x y s t = spikes x y (s^2) (t^2) := by
    simp only [spikes, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      outer_mul, h.perp, h.symm.perp, h.left, h.right, zero_smul, one_smul, smul_zero,
      zero_add, add_zero, smul_smul, pow_two]
  unfold Moments
  simp only [he, h.trace, Complex.ofReal_re, and_self]

theorem state_action (x y : Sites → ℂ) (s t : ℝ) {U : Mat Sites}
    (hu : U ∈ unitaryGroup Sites ℂ) :
    U * state x y s t * Uᴴ = state (U *ᵥ x) (U *ᵥ y) s t := by
  simp only [state, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Frames.right hu, spikes_action]

theorem state_density {x y : Sites → ℂ} (h : OrthoPair x y) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (state x y s t).PosSemidef ∧ (state x y s t).trace = 1 := by
  constructor
  · exact (Matrix.PosSemidef.one.add (((outer_pos x).smul hs).add
      ((outer_pos y).smul ht))).smul (show 0 ≤ (9+s+t)⁻¹ by positivity)
  · have hn : 9+s+t ≠ 0 := by positivity
    rw [state, trace_smul, trace_add, h.trace, trace_one, Complex.real_smul]
    have he : (↑(Fintype.card Sites) : ℂ) + ↑(s+t) = ((9+s+t : ℝ) : ℂ) := by
      norm_num [Fintype.card_prod, Sites, Three, add_assoc]
    rw [he, Complex.ofReal_inv]
    exact inv_mul_cancel₀ (by exact_mod_cast hn)

end E19
