import E19.Phase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Separable two-by-two block matrices with scalar diagonal blocks

A square contraction is the arithmetic mean of two unitaries, by taking
two opposite phases for each singular value. Spectral projections of each
unitary give a finite product decomposition of the block matrix.
-/
noncomputable section
namespace E19.Phase
open Matrix Frames
open scoped ComplexOrder MatrixOrder ComplexConjugate Kronecker Matrix.Norms.L2Operator

variable {m n : Type} [Fintype n] [DecidableEq n]

private theorem arc {d : ℝ} (hd : d^2 ≤ 1) :
    ∃ z : ℂ, conj z * z = 1 ∧ z + conj z = (d : ℂ) + (d : ℂ) := by
  let y := Real.sqrt (1 - d^2)
  have ey : (y : ℂ)^2 = 1 - (d : ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hd)
  refine ⟨(d : ℂ) + (y : ℂ) * Complex.I, ?_, ?_⟩
  · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ey - (y : ℂ)^2 * Complex.I_sq
  · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

private theorem unit_diag (z : n → ℂ) (hz : ∀ i, conj (z i) * z i = 1) :
    diagonal z ∈ unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal]
  convert diagonal_one (α := ℂ) (n := n) using 1
  exact congrArg diagonal (funext hz)

private theorem diag_le (T U V : Mat n) (hU : U ∈ unitaryGroup n ℂ)
    (hV : V ∈ unitaryGroup n ℂ) (hT : Tᴴ*T ≤ 1)
    (d : n → ℝ) (e : U * T * V = diagonal fun i => (d i : ℂ)) :
    ∀ i, d i ^ 2 ≤ 1 := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hT)).conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, left hV] at h
  have he : Vᴴ * (Tᴴ*T) * V = (U*T*V)ᴴ * (U*T*V) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, left hU,
      Matrix.one_mul]
  rw [he, e, diagonal_conjTranspose, diagonal_mul_diagonal] at h
  intro i
  have hi := h.diag_nonneg (i := i)
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, diagonal_apply_eq, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, ← pow_two] at hi
  exact_mod_cast (sub_nonneg.mp hi)

theorem average {T : Mat n} (hT : Tᴴ*T ≤ 1) :
    ∃ U V : Mat n, U ∈ unitaryGroup n ℂ ∧ V ∈ unitaryGroup n ℂ ∧ U + V = T + T := by
  obtain ⟨A,B,d,hA,hB,_,e⟩ := svd T
  choose z hz he using fun i => arc (diag_le T A B hA hB hT d e i)
  let Z := diagonal z
  have hZ : Z ∈ unitaryGroup n ℂ := unit_diag z hz
  have h : Z + Zᴴ = A*T*B + A*T*B := by
    unfold Z
    rw [diagonal_conjTranspose, e, diagonal_add, diagonal_add]
    exact congrArg diagonal (funext he)
  refine ⟨Aᴴ*Z*Bᴴ, Aᴴ*Zᴴ*Bᴴ, mul_mem (mul_mem (adj hA) hZ) (adj hB),
    mul_mem (mul_mem (adj hA) (adj hZ)) (adj hB), ?_⟩
  rw [← Matrix.add_mul, ← Matrix.mul_add, h, Matrix.mul_add, Matrix.add_mul]
  simp only [← Matrix.mul_assoc, left hA, Matrix.one_mul, Matrix.mul_assoc T B, right hB,
    Matrix.mul_one]

omit [Fintype n] [DecidableEq n] in
private theorem part_sum {κ : Type} [Fintype κ] (α : κ → Mat Two) (P : κ → Mat n)
    (i j : Two) : part (∑ k, α k ⊗ₖ P k) i j = ∑ k, α k i j • P k := by
  ext x y
  simp [part, Matrix.sum_apply]

theorem unit_block {U : Mat n} (hU : U ∈ unitaryGroup n ℂ) (a b : ℝ) :
    Separable (block (0 : Two) 1 (a^2 • (1 : Mat n)) ((a*b) • U) (b^2 • 1)) := by
  obtain ⟨κ,_,z,P,hz,hP,hs,he⟩ := spectral hU
  let w (i : κ) : Two → ℂ := ![(a : ℂ) * z i, b]
  let α := fun i => outer (w i) (w i)
  have e₀ (i : κ) : α i 0 0 = ((a^2 : ℝ) : ℂ) := by
    simp only [α, w, outer_apply, Matrix.cons_val_zero, map_mul, Complex.conj_ofReal,
      Complex.ofReal_pow]
    linear_combination (a : ℂ)^2 * hz i
  have e₁ (i : κ) : α i 1 1 = ((b^2 : ℝ) : ℂ) := by simp [α, w, pow_two]
  have e₂ (i : κ) : α i 0 1 = ((a*b : ℝ) : ℂ) * z i := by simp [α, w]; ring
  have e₃ (i : κ) : α i 1 0 = star (((a*b : ℝ) : ℂ) * z i) := by
    simp [α, w]
    ring
  have h₀ : ∑ i, α i 0 0 • P i = a^2 • (1 : Mat n) := by
    simp_rw [e₀, ← Finset.smul_sum, hs, Complex.coe_smul]
  have h₁ : ∑ i, α i 1 1 • P i = b^2 • (1 : Mat n) := by
    simp_rw [e₁, ← Finset.smul_sum, hs, Complex.coe_smul]
  have h₂ : ∑ i, α i 0 1 • P i = (a*b) • U := by
    simp_rw [e₂, mul_smul, ← Finset.smul_sum, he, Complex.coe_smul]
    rw [mul_smul]
  have h₃ : ∑ i, α i 1 0 • P i = ((a*b) • U)ᴴ := by
    rw [← h₂, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e₂, e₃, Matrix.conjTranspose_smul, (hP i).isHermitian.eq]
  refine ⟨κ, inferInstance, α, P, fun _ => outer_pos _, hP, ?_⟩
  apply part_ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block, part_sum, h₀, h₁, h₂, h₃]

private theorem rescale {T : Mat n} {r : ℝ} (hr : 0 < r) (hT : Tᴴ*T ≤ r^2 • 1) :
    (r⁻¹ • T)ᴴ * (r⁻¹ • T) ≤ 1 := by
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← pow_two]
  have h := smul_le_smul_of_nonneg_left hT (sq_nonneg r⁻¹)
  rw [inv_pow]
  rwa [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul] at h

private theorem balanced (r s : ℝ) {T : Mat n} (hT : Tᴴ*T ≤ 1) :
    Separable (block (0 : Two) 1 (r^2 • (1 : Mat n)) ((r*s) • T) (s^2 • 1)) := by
  obtain ⟨U,V,hU,hV,h⟩ := average hT
  have hs := ((unit_block hU r s).add (unit_block hV r s)).scale
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  rw [block_add, block_scale, ← smul_add (r*s) U V, h, smul_add (r*s) T T] at hs
  have half (M : Mat n) : (2 : ℝ)⁻¹ • (M+M) = M := by
    rw [← two_smul ℝ M, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simpa only [half] using hs

/-- The two diagonal blocks can have different positive coefficients. -/
theorem contraction [Fintype m] [DecidableEq m] (i j : m) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {T : Mat n} (hT : Tᴴ*T ≤ (a*b) • 1) :
    Separable (block i j (a • (1 : Mat n)) T (b • 1)) := by
  have hp : 0 < Real.sqrt a * Real.sqrt b := by positivity
  have h : (Real.sqrt a * Real.sqrt b)^2 = a*b := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  rw [← h] at hT
  have hs := balanced (Real.sqrt a) (Real.sqrt b) (rescale hp hT)
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, smul_inv_smul₀ hp.ne'] at hs
  simpa using block_map i j (1 : Mat n) hs

end E19.Phase
